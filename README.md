# Best member of the auxiliary family for the necklace on eight beads

## Original statement

In the family of Section 8.1 with $n=4$ and $k=2$, the member with $p_0=\frac{1}{10}$ and $p_1=\frac{1}{40}$ has the $4$-necklace distribution as its $(a,b)$ marginal and Ingleton value $\square(abcd)=\log\frac45$, and every member with $p_0,p_1\ge 0$ and $p_0+p_1=\frac18$ has $\square(abcd)\ge\log\frac45$.

## Source or original work

Laszlo Csirmaz and Elod P. Csirmaz, arXiv 2612.04559 version 2, Section 8, opening paragraph, page 25, proved in Sections 8.2 and 8.3, pages 27 to 28.

## Definitions and assumptions

For each residue $a$ modulo $4$ the family member gives probability $p_0$ to $(a,a,a,a)$ and to $(a,a+1,a,a+1)$, and probability $p_1$ to $(a,a,a-1,a+1)$ and to $(a,a+1,a+1,a)$, all modulo $4$. Entropies use natural logarithms. In the notation of Section 8.2, $x_0=8p_0$ and $x_1=8p_1$, so the special member has $x_0=\frac45$ and $x_1=\frac15$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 8, The Ingleton score of the necklace distribution, introduction before Section 8.1

https://arxiv.org/pdf/2612.04559v2

Paper 6b2a2e67c055d8e48efa9c48 / 3 / s8intro

SHA-256: 536f79cf4a62d4d96463ae48757beb94d6ef9ef156bd05e6f74aa122e0f3ccc0

Page 25, Section 8, opening paragraph, third sentence, the value obtained in Section 8.3 for the necklace on eight beads

For n = 4, none of the extensive computations, taking several thousand CPU hours, gave a lower Ingleton value, and we conjecture that the value log(4/5) obtained below is the Ingleton score of the n = 4 necklace distribution (see Conjecture 4).
