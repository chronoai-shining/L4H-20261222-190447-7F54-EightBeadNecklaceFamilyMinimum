import Target

abbrev NAtom := Fin 4 × Fin 4 × Fin 4 × Fin 4

def nEdge (j : Fin 2) (ω : NAtom) : Prop :=
  (ω.2.1.val = ω.1.val ∧
    (ω.2.2.1.val : ℤ) = ((ω.1.val : ℤ) + familyOffset j) % 4 ∧
    (ω.2.2.2.val : ℤ) = ((ω.2.1.val : ℤ) - familyOffset j) % 4) ∨
  (ω.2.1.val = (ω.1.val + 1) % 4 ∧
    (ω.2.2.1.val : ℤ) = ((ω.1.val : ℤ) - familyOffset j) % 4 ∧
    (ω.2.2.2.val : ℤ) = ((ω.2.1.val : ℤ) + familyOffset j) % 4)

instance (j : Fin 2) (ω : NAtom) : Decidable (nEdge j ω) := by
  unfold nEdge
  infer_instance

def nCoeff {β : Type} [DecidableEq β] (f : NAtom → β) (y : β) (j : Fin 2) : ℕ :=
  ((Finset.univ : Finset NAtom).filter fun ω => f ω = y ∧ nEdge j ω).card

def nProfile {β : Type} [DecidableEq β] (f : NAtom → β) (y : β) : ℕ × ℕ :=
  (nCoeff f y 0,nCoeff f y 1)

theorem nFiber {β : Type} [DecidableEq β] (p : Fin 2 → ℝ) (f : NAtom → β) (y : β) :
    (∑ ω ∈ (Finset.univ : Finset NAtom).filter (fun ω => f ω = y), familyLaw 2 p ω) =
      (nProfile f y).1 * p 0 + (nProfile f y).2 * p 1 := by
  have step (ω : NAtom) : familyLaw 2 p ω = ∑ j : Fin 2, if nEdge j ω then p j else 0 := by
    rfl
  simp_rw [step]
  rw [Finset.sum_comm,Fin.sum_univ_two]
  unfold nProfile nCoeff
  congr 1 <;> rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const] <;> simp [nsmul_eq_mul]

noncomputable def nValue (p : Fin 2 → ℝ) (c : ℕ × ℕ) : ℝ :=
  Real.negMulLog ((c.1 : ℝ) * p 0 + (c.2 : ℝ) * p 1)

def nCount {β : Type} [Fintype β] [DecidableEq β] (f : NAtom → β) (c : ℕ × ℕ) : ℕ :=
  (Finset.univ.filter fun y => nProfile f y = c).card

theorem nHistogram {β : Type} [Fintype β] [DecidableEq β] (p : Fin 2 → ℝ)
    (f : NAtom → β) (profiles : Finset (ℕ × ℕ))
    (h : ∀ y, nProfile f y ∈ profiles) :
    entropyOfMap (familyLaw 2 p) f = ∑ c ∈ profiles, (nCount f c : ℝ) * nValue p c := by
  unfold entropyOfMap
  simp_rw [nFiber p f]
  change (∑ y, nValue p (nProfile f y)) = _
  calc
    _ = ∑ y : β, ∑ c ∈ profiles, if nProfile f y = c then nValue p c else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_ite_eq,ite_eq_left (h y)]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [← Finset.sum_filter,Finset.sum_const]
      simp [nCount]
