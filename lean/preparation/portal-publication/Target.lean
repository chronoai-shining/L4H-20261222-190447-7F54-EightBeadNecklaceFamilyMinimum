import Mathlib

/-- Shannon entropy in nats of the image of a finite mass function `p` on `Ω` under a map `f`:
the sum over the values `y` of `negMulLog` of the total mass of the fibre of `y`, so that
`negMulLog 0 = 0` as in the convention of Section 2 of the edition. -/
noncomputable def entropyOfMap {Ω β : Type} [Fintype Ω] [Fintype β] [DecidableEq β]
    (p : Ω → ℝ) (f : Ω → β) : ℝ :=
  ∑ y : β, Real.negMulLog (∑ ω ∈ Finset.univ.filter (fun ω => f ω = y), p ω)

/-- The `n`-necklace law of Section 3 and Section 8 of the edition: the pair `(a, b)` takes values
in `Fin n`, with mass `1 / (2 n)` when `b = a` or `b = a + 1` modulo `n`, and mass zero otherwise. -/
noncomputable def necklaceLaw (n : ℕ) (x : Fin n × Fin n) : ℝ :=
  if x.2.val = x.1.val ∨ x.2.val = (x.1.val + 1) % n then 1 / (2 * (n : ℝ)) else 0

/-- Mutual information `I(f, g) = H(f) + H(g) - H(f g)` in nats under the mass function `p`. -/
noncomputable def mutualInfoOf {Ω β γ : Type} [Fintype Ω] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (p : Ω → ℝ) (f : Ω → β) (g : Ω → γ) : ℝ :=
  entropyOfMap p f + entropyOfMap p g - entropyOfMap p (fun ω => (f ω, g ω))

/-- Conditional mutual information `I(f, g | h) = H(f h) + H(g h) - H(f g h) - H(h)` in nats. -/
noncomputable def condMutualInfoOf {Ω β γ δ : Type} [Fintype Ω] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (p : Ω → ℝ) (f : Ω → β) (g : Ω → γ) (h : Ω → δ) : ℝ :=
  entropyOfMap p (fun ω => (f ω, h ω)) + entropyOfMap p (fun ω => (g ω, h ω))
    - entropyOfMap p (fun ω => (f ω, g ω, h ω)) - entropyOfMap p h

/-- The Ingleton expression (2) of the edition for a joint mass function of `(a, b, c, d)`:
`- I(a, b) + I(a, b | c) + I(a, b | d) + I(c, d)`, in nats. -/
noncomputable def ingletonValue {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (p : A × B × C × D → ℝ) : ℝ :=
  - mutualInfoOf p (fun ω => ω.1) (fun ω => ω.2.1)
    + condMutualInfoOf p (fun ω => ω.1) (fun ω => ω.2.1) (fun ω => ω.2.2.1)
    + condMutualInfoOf p (fun ω => ω.1) (fun ω => ω.2.1) (fun ω => ω.2.2.2)
    + mutualInfoOf p (fun ω => ω.2.2.1) (fun ω => ω.2.2.2)

/-- `p` is a joint mass function of `(a, b, c, d)` on finite alphabets whose marginal law of
`(a, b)` is `q`: all masses are nonnegative and summing over `c` and `d` gives `q`. -/
def IsExtensionOf {A B C D : Type} [Fintype C] [Fintype D]
    (q : A × B → ℝ) (p : A × B × C × D → ℝ) : Prop :=
  (∀ ω, 0 ≤ p ω) ∧ ∀ a b, ∑ c : C, ∑ d : D, p (a, b, c, d) = q (a, b)

/-- Offset of the option of index `j` in the case `a = b` of Section 8.1 of the edition:
option `2 i` moves `c` to `a + i` and option `2 i + 1` moves `c` to `a - 1 - i`, giving the
offsets `0, -1, 1, -2, 2, ...`. -/
def familyOffset (j : ℕ) : ℤ :=
  if j % 2 = 0 then ((j / 2 : ℕ) : ℤ) else -(((j + 1) / 2 : ℕ) : ℤ)

/-- The joint mass function of `(a, b, c, d)` of Section 8.1 of the edition for the `n`-necklace
with `n = 2 k`, all four variables taking values in `Fin n`, with weights `p 0, ..., p (k - 1)`.
When `b = a` the option of index `j` is `(c, d) = (a + e, b - e)` with `e = familyOffset j`, and
when `b = a + 1` modulo `n` it is `(c, d) = (a - e, b + e)`; that option has mass `p j`. -/
noncomputable def familyLaw (k : ℕ) (p : Fin k → ℝ)
    (ω : Fin (2 * k) × Fin (2 * k) × Fin (2 * k) × Fin (2 * k)) : ℝ :=
  ∑ j : Fin k,
    if (ω.2.1.val = ω.1.val ∧
          (ω.2.2.1.val : ℤ) = ((ω.1.val : ℤ) + familyOffset j) % ((2 * k : ℕ) : ℤ) ∧
          (ω.2.2.2.val : ℤ) = ((ω.2.1.val : ℤ) - familyOffset j) % ((2 * k : ℕ) : ℤ)) ∨
        (ω.2.1.val = (ω.1.val + 1) % (2 * k) ∧
          (ω.2.2.1.val : ℤ) = ((ω.1.val : ℤ) - familyOffset j) % ((2 * k : ℕ) : ℤ) ∧
          (ω.2.2.2.val : ℤ) = ((ω.2.1.val : ℤ) + familyOffset j) % ((2 * k : ℕ) : ℤ))
    then p j else 0

/-- The weights `x 0, ..., x (k - 1)` extended by zero to all indices, so that `x k = 0` as in
Section 8.2 of the edition. -/
def extendWeights (k : ℕ) (x : Fin k → ℝ) (i : ℕ) : ℝ :=
  if h : i < k then x ⟨i, h⟩ else 0

/-- Formula (22) of the edition for weights `x 0, ..., x (k - 1)` with the convention `x k = 0`:
`- 3 Σ_{i<k} J(x_i) + 2 Σ_{i<k} J(x_i + x_{i+1}) + J(x_0 + x_0) - J(2)` where `J = negMulLog`. -/
noncomputable def familyObjective (k : ℕ) (x : Fin k → ℝ) : ℝ :=
  -3 * ∑ i ∈ Finset.range k, Real.negMulLog (extendWeights k x i)
    + 2 * ∑ i ∈ Finset.range k,
        Real.negMulLog (extendWeights k x i + extendWeights k x (i + 1))
    + Real.negMulLog (extendWeights k x 0 + extendWeights k x 0) - Real.negMulLog 2

/-- Section 8.3 of the edition for `n = 4`, that is `k = 2`: the member of the family of Section 8.1
with `p 0 = 1 / 10` and `p 1 = 1 / 40` (so `x 0 = 4 / 5` and `x 1 = 1 / 5`) is a joint distribution
whose law of `(a, b)` is the `4`-necklace and whose Ingleton value is `log (4 / 5)`, and no member
of this family, with nonnegative weights of sum `1 / 8`, has a smaller Ingleton value. -/
def wishpool_target_prop : Prop :=
  IsExtensionOf (necklaceLaw (2 * 2)) (familyLaw 2 ![1 / 10, 1 / 40]) ∧
    ingletonValue (familyLaw 2 ![1 / 10, 1 / 40]) = Real.log (4 / 5) ∧
    ∀ p : Fin 2 → ℝ, (∀ j, 0 ≤ p j) → ∑ j, p j = 1 / 8 →
      Real.log (4 / 5) ≤ ingletonValue (familyLaw 2 p)
