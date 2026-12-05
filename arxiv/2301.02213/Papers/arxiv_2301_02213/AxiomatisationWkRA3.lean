module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Jipsen, Jaš Šemrl, "Representable and
   diagonally representable weakening relation algebras", arXiv:2301.02213 (v1),
   https://arxiv.org/abs/2301.02213. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02213.AxiomatisationWkRA2

import Mathlib.Order.PrimeSeparator

/-!
# Section 4: $\Phi_3$, Lemma 2 Repair, and Soundness for $\mathsf{wkRA}_3$

First-order theories $\Phi_3$ and $\Phi_3^{\sharp}$ on bounded cyclic involutive unital
$d\ell$-magmas, the five relevance-frame conditions of Lemma 2 (`lem:phi3frame`), the sharp
frame-correspondence equivalence $\mathcal{A} \models \Phi_3^{\sharp} \iff
\mathcal{F}(\mathcal{A}) \models \mathrm{frame}(\Phi_3)$, the true right-to-left direction
$\mathcal{F}(\mathcal{A}) \models \mathrm{frame}(\Phi_3) \implies \mathcal{A} \models \Phi_3$
of Lemma 2, and the true soundness direction $\mathcal{A} \in \mathsf{wkRA}_3 \implies
\mathcal{F}(\mathcal{A}) \models \mathrm{frame}(\Phi_3)$ of Theorem 2 (`theo:wk2`).

Counterexamples refuting the converse implication $\mathcal{A} \models \Phi_3 \implies
\mathcal{F}(\mathcal{A}) \models \mathrm{frame}(\Phi_3)$ of Lemma 2 and the completeness
implication $\mathcal{A} \models \Phi_3 \implies \mathcal{A} \in \mathsf{wkRA}_3$ of
Theorem 2 are formalized in `Papers/arxiv-2301.02213/AxiomatisationWkRA3Counterexamples.lean`.

## Main declarations

- `SatisfiesPhi3`, `satisfiesPhi3_iff`: the literal first-order theory $\Phi_3$ extending
  $\Phi_2$ (`main.tex:559-570`).
- `SatisfiesPhi3Sharp`, `satisfiesPhi3Sharp_iff`: the sharp equational repair $\Phi_3^{\sharp}$
  replacing the conditional quasiequations `(4)` and `(5)` of $\Phi_3$ with unconditional
  inequalities `(4')` and `(5')`.
- `SatisfiesPhi3Frame`, `satisfiesPhi3Frame_iff`: the five frame conditions `wk3r1`, `wk3r3`,
  `wk3i1`, `wk3i2`, `wk3i3` extending `SatisfiesPhi2Frame` (`main.tex:572-585`).
- `satisfiesPhi3Sharp_iff_satisfiesPhi3Frame`: sharp frame correspondence
  $\mathcal{A} \models \Phi_3^{\sharp} \iff \mathcal{F}(\mathcal{A}) \models \mathrm{frame}(\Phi_3)$
  for every bounded cyclic involutive unital $d\ell$-magma $\mathcal{A}$.
- `satisfiesPhi3_of_satisfiesPhi3Frame`: right-to-left implication of Lemma 2 for literal $\Phi_3$.
- `inWkRA_three_imp_satisfiesPhi3Frame`, `inWkRA_three_imp_satisfiesPhi3`,
  `inWkRA_three_imp_satisfiesPhi3Sharp`: soundness direction of Theorem 2 for $\mathsf{wkRA}_3$.

## Source correspondence

From `main.tex` (`arXiv:2301.02213v1`), Section 4
(`main.tex:559-611`):
- Definition (`main.tex:559-570`): `SatisfiesPhi3`, `satisfiesPhi3_iff`.
- Lemma 2 (`lem:phi3frame`, `main.tex:572-585`): `SatisfiesPhi3Frame`, `satisfiesPhi3Frame_iff`,
  `satisfiesPhi3Sharp_iff_satisfiesPhi3Frame`, `satisfiesPhi3_of_satisfiesPhi3Frame`.
- Theorem 2 (`theo:wk2`, `main.tex:601-611`): `inWkRA_three_imp_satisfiesPhi3Frame`,
  `inWkRA_three_imp_satisfiesPhi3`, `inWkRA_three_imp_satisfiesPhi3Sharp`.

## Standard axioms

All proofs in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

universe u

namespace Papers.arxiv_2301_02213

open CyclicInvolutiveUnitalDLatticeMagma

/-! ### First-Order Theories $\Phi_3$, $\Phi_3^{\sharp}$, and Frame Conditions -/

section Definitions

/-- Literal first-order theory $\Phi_3$ (`main.tex:559-570`) on a bounded cyclic involutive
unital $d\ell$-magma `A`. -/
def SatisfiesPhi3 (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] : Prop :=
  SatisfiesPhi2 A ∧
    (∀ s t u : A, s * t ≤ ~u → t * u ≤ ~s) ∧
    (∀ s t u v : A, s ⊓ (t * u) ≤ ((s * v) ⊓ t) * u ⊔ t * (u ⊓ ~v)) ∧
    (∀ s s' t t' : A, 1 ⊓ (~s' * s) ⊓ (t * ~t') ≤ zero → s * t ≤ (s ⊓ s') * t ⊔ s * (t ⊓ t')) ∧
    (∀ s t u : A, 1 ⊓ s ⊓ zero = ⊥ → (s ⊓ 1) * (t * u) ≤ ((s ⊓ 1) * t) * u) ∧
    (∀ s t u : A, 1 ⊓ u ⊓ zero = ⊥ → (s * t) * (u ⊓ 1) ≤ s * (t * (u ⊓ 1)))

/-- Definitional equivalence unfolding `SatisfiesPhi3` into `SatisfiesPhi2` and its five axioms. -/
theorem satisfiesPhi3_iff (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    SatisfiesPhi3 A ↔
      SatisfiesPhi2 A ∧
        (∀ s t u : A, s * t ≤ ~u → t * u ≤ ~s) ∧
        (∀ s t u v : A, s ⊓ (t * u) ≤ ((s * v) ⊓ t) * u ⊔ t * (u ⊓ ~v)) ∧
        (∀ s s' t t' : A, 1 ⊓ (~s' * s) ⊓ (t * ~t') ≤ zero → s * t ≤ (s ⊓ s') * t ⊔ s * (t ⊓ t')) ∧
        (∀ s t u : A, 1 ⊓ s ⊓ zero = ⊥ → (s ⊓ 1) * (t * u) ≤ ((s ⊓ 1) * t) * u) ∧
        (∀ s t u : A, 1 ⊓ u ⊓ zero = ⊥ → (s * t) * (u ⊓ 1) ≤ s * (t * (u ⊓ 1))) :=
  Iff.rfl

/-- Underlying `SatisfiesPhi2 A` from `SatisfiesPhi3 A`. -/
theorem SatisfiesPhi3.toSatisfiesPhi2 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (h : SatisfiesPhi3 A) : SatisfiesPhi2 A :=
  h.1

/-- Rotation axiom `(1)` of $\Phi_3$: $s ; t \le {\sim}u \implies t ; u \le {\sim}s$. -/
theorem SatisfiesPhi3.rotate {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (h : SatisfiesPhi3 A) {s t u : A} (hst : s * t ≤ ~u) : t * u ≤ ~s :=
  h.2.1 s t u hst

/-- Maddux's axiom `(2)` of $\Phi_3$. -/
theorem SatisfiesPhi3.maddux {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (h : SatisfiesPhi3 A) (s t u v : A) :
    s ⊓ (t * u) ≤ ((s * v) ⊓ t) * u ⊔ t * (u ⊓ ~v) :=
  h.2.2.1 s t u v

/-- Third formula `(3)` of $\Phi_3$. -/
theorem SatisfiesPhi3.quasi3 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (h : SatisfiesPhi3 A) {s s' t t' : A} (h0 : 1 ⊓ (~s' * s) ⊓ (t * ~t') ≤ zero) :
    s * t ≤ (s ⊓ s') * t ⊔ s * (t ⊓ t') :=
  h.2.2.2.1 s s' t t' h0

/-- Fourth formula `(4)` of $\Phi_3$. -/
theorem SatisfiesPhi3.quasi4 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (h : SatisfiesPhi3 A) {s t u : A} (h0 : 1 ⊓ s ⊓ zero = ⊥) :
    (s ⊓ 1) * (t * u) ≤ ((s ⊓ 1) * t) * u :=
  h.2.2.2.2.1 s t u h0

/-- Fifth formula `(5)` of $\Phi_3$. -/
theorem SatisfiesPhi3.quasi5 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (h : SatisfiesPhi3 A) {s t u : A} (h0 : 1 ⊓ u ⊓ zero = ⊥) :
    (s * t) * (u ⊓ 1) ≤ s * (t * (u ⊓ 1)) :=
  h.2.2.2.2.2 s t u h0

/-- Sharp equational repair $\Phi_3^{\sharp}$ of $\Phi_3$, replacing the conditional
quasiequations `(4)` and `(5)` with unconditional inequalities `(4')` and `(5')` so that
$\mathcal{A} \models \Phi_3^{\sharp} \iff \mathcal{F}(\mathcal{A}) \models \mathrm{frame}(\Phi_3)$
holds on every bounded cyclic involutive unital $d\ell$-magma. -/
def SatisfiesPhi3Sharp (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] : Prop :=
  SatisfiesPhi2 A ∧
    (∀ s t u : A, s * t ≤ ~u → t * u ≤ ~s) ∧
    (∀ s t u v : A, s ⊓ (t * u) ≤ ((s * v) ⊓ t) * u ⊔ t * (u ⊓ ~v)) ∧
    (∀ s s' t t' : A, 1 ⊓ (~s' * s) ⊓ (t * ~t') ≤ zero → s * t ≤ (s ⊓ s') * t ⊔ s * (t ⊓ t')) ∧
    (∀ s t u : A, 1 ⊓ s ⊓ ((t * u) * ~(((s ⊓ 1) * t) * u)) ≤ zero) ∧
    (∀ s t u : A, 1 ⊓ u ⊓ (~(s * (t * (u ⊓ 1))) * (s * t)) ≤ zero)

/-- Definitional equivalence unfolding `SatisfiesPhi3Sharp`. -/
theorem satisfiesPhi3Sharp_iff (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    SatisfiesPhi3Sharp A ↔
      SatisfiesPhi2 A ∧
        (∀ s t u : A, s * t ≤ ~u → t * u ≤ ~s) ∧
        (∀ s t u v : A, s ⊓ (t * u) ≤ ((s * v) ⊓ t) * u ⊔ t * (u ⊓ ~v)) ∧
        (∀ s s' t t' : A, 1 ⊓ (~s' * s) ⊓ (t * ~t') ≤ zero → s * t ≤ (s ⊓ s') * t ⊔ s * (t ⊓ t')) ∧
        (∀ s t u : A, 1 ⊓ s ⊓ ((t * u) * ~(((s ⊓ 1) * t) * u)) ≤ zero) ∧
        (∀ s t u : A, 1 ⊓ u ⊓ (~(s * (t * (u ⊓ 1))) * (s * t)) ≤ zero) :=
  Iff.rfl

/-- Underlying `SatisfiesPhi2 A` from `SatisfiesPhi3Sharp A`. -/
theorem SatisfiesPhi3Sharp.toSatisfiesPhi2 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (h : SatisfiesPhi3Sharp A) : SatisfiesPhi2 A :=
  h.1

/-- Rotation axiom `(1)` from `SatisfiesPhi3Sharp A`. -/
theorem SatisfiesPhi3Sharp.rotate {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (h : SatisfiesPhi3Sharp A) {s t u : A} (hst : s * t ≤ ~u) : t * u ≤ ~s :=
  h.2.1 s t u hst

/-- Maddux's axiom `(2)` from `SatisfiesPhi3Sharp A`. -/
theorem SatisfiesPhi3Sharp.maddux {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (h : SatisfiesPhi3Sharp A) (s t u v : A) :
    s ⊓ (t * u) ≤ ((s * v) ⊓ t) * u ⊔ t * (u ⊓ ~v) :=
  h.2.2.1 s t u v

/-- Third formula `(3)` from `SatisfiesPhi3Sharp A`. -/
theorem SatisfiesPhi3Sharp.quasi3 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (h : SatisfiesPhi3Sharp A) {s s' t t' : A} (h0 : 1 ⊓ (~s' * s) ⊓ (t * ~t') ≤ zero) :
    s * t ≤ (s ⊓ s') * t ⊔ s * (t ⊓ t') :=
  h.2.2.2.1 s s' t t' h0

/-- Sharp fourth formula `(4')` from `SatisfiesPhi3Sharp A`. -/
theorem SatisfiesPhi3Sharp.ineq4 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (h : SatisfiesPhi3Sharp A) (s t u : A) :
    1 ⊓ s ⊓ ((t * u) * ~(((s ⊓ 1) * t) * u)) ≤ zero :=
  h.2.2.2.2.1 s t u

/-- Sharp fifth formula `(5')` from `SatisfiesPhi3Sharp A`. -/
theorem SatisfiesPhi3Sharp.ineq5 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (h : SatisfiesPhi3Sharp A) (s t u : A) :
    1 ⊓ u ⊓ (~(s * (t * (u ⊓ 1))) * (s * t)) ≤ zero :=
  h.2.2.2.2.2 s t u

/-- Frame conditions (`lem:phi3frame`, `main.tex:572-585`) extending `SatisfiesPhi2Frame`. -/
def SatisfiesPhi3Frame {F : Type u} (ℱ : RelevanceFrame F) : Prop :=
  SatisfiesPhi2Frame ℱ ∧
    (∀ a b c : F, ℱ.RMin a b c → ℱ.R b a (ℱ.hat c)) ∧
    (∀ a b c : F, ℱ.R a (ℱ.hat b) (ℱ.hat c) → ℱ.R b (ℱ.hat c) (ℱ.hat a)) ∧
    (∀ a b c : F, ℱ.RMin a b c →
      ∃ d : F, d = ℱ.hat d ∧ ℱ.I d ∧ ℱ.R d (ℱ.hat b) b ∧ ℱ.R d c (ℱ.hat c)) ∧
    (∀ a b c d : F, d = ℱ.hat d → ℱ.I d → ℱ.R a d a → ℱ.RMin a b c → ℱ.R b d b) ∧
    (∀ a b c d : F, d = ℱ.hat d → ℱ.I d → ℱ.R a a d → ℱ.RMin a b c → ℱ.R c c d)

/-- Definitional equivalence unfolding `SatisfiesPhi3Frame`. -/
theorem satisfiesPhi3Frame_iff {F : Type u} (ℱ : RelevanceFrame F) :
    SatisfiesPhi3Frame ℱ ↔
      SatisfiesPhi2Frame ℱ ∧
        (∀ a b c : F, ℱ.RMin a b c → ℱ.R b a (ℱ.hat c)) ∧
        (∀ a b c : F, ℱ.R a (ℱ.hat b) (ℱ.hat c) → ℱ.R b (ℱ.hat c) (ℱ.hat a)) ∧
        (∀ a b c : F, ℱ.RMin a b c →
          ∃ d : F, d = ℱ.hat d ∧ ℱ.I d ∧ ℱ.R d (ℱ.hat b) b ∧ ℱ.R d c (ℱ.hat c)) ∧
        (∀ a b c d : F, d = ℱ.hat d → ℱ.I d → ℱ.R a d a → ℱ.RMin a b c → ℱ.R b d b) ∧
        (∀ a b c d : F, d = ℱ.hat d → ℱ.I d → ℱ.R a a d → ℱ.RMin a b c → ℱ.R c c d) :=
  Iff.rfl

/-- Underlying `SatisfiesPhi2Frame ℱ` from `SatisfiesPhi3Frame ℱ`. -/
theorem SatisfiesPhi3Frame.toSatisfiesPhi2Frame {F : Type u} {ℱ : RelevanceFrame F}
    (h : SatisfiesPhi3Frame ℱ) : SatisfiesPhi2Frame ℱ :=
  h.1

/-- Condition `wk3r1` (`main.tex:577`) from `SatisfiesPhi3Frame ℱ`. -/
theorem SatisfiesPhi3Frame.wk3r1 {F : Type u} {ℱ : RelevanceFrame F}
    (h : SatisfiesPhi3Frame ℱ) {a b c : F} (hRMin : ℱ.RMin a b c) : ℱ.R b a (ℱ.hat c) :=
  h.2.1 a b c hRMin

/-- Condition `wk3r3` (`main.tex:579`) from `SatisfiesPhi3Frame ℱ`. -/
theorem SatisfiesPhi3Frame.wk3r3 {F : Type u} {ℱ : RelevanceFrame F}
    (h : SatisfiesPhi3Frame ℱ) {a b c : F} (hR : ℱ.R a (ℱ.hat b) (ℱ.hat c)) :
    ℱ.R b (ℱ.hat c) (ℱ.hat a) :=
  h.2.2.1 a b c hR

/-- Condition `wk3i1` (`main.tex:581`) from `SatisfiesPhi3Frame ℱ`. -/
theorem SatisfiesPhi3Frame.wk3i1 {F : Type u} {ℱ : RelevanceFrame F}
    (h : SatisfiesPhi3Frame ℱ) {a b c : F} (hRMin : ℱ.RMin a b c) :
    ∃ d : F, d = ℱ.hat d ∧ ℱ.I d ∧ ℱ.R d (ℱ.hat b) b ∧ ℱ.R d c (ℱ.hat c) :=
  h.2.2.2.1 a b c hRMin

/-- Condition `wk3i2` (`main.tex:582`) from `SatisfiesPhi3Frame ℱ`. -/
theorem SatisfiesPhi3Frame.wk3i2 {F : Type u} {ℱ : RelevanceFrame F}
    (h : SatisfiesPhi3Frame ℱ) {a b c d : F} (hhat : d = ℱ.hat d) (hId : ℱ.I d)
    (hRada : ℱ.R a d a) (hRMin : ℱ.RMin a b c) : ℱ.R b d b :=
  h.2.2.2.2.1 a b c d hhat hId hRada hRMin

/-- Condition `wk3i3` (`main.tex:583`) from `SatisfiesPhi3Frame ℱ`. -/
theorem SatisfiesPhi3Frame.wk3i3 {F : Type u} {ℱ : RelevanceFrame F}
    (h : SatisfiesPhi3Frame ℱ) {a b c d : F} (hhat : d = ℱ.hat d) (hId : ℱ.I d)
    (hRaad : ℱ.R a a d) (hRMin : ℱ.RMin a b c) : ℱ.R c c d :=
  h.2.2.2.2.2 a b c d hhat hId hRaad hRMin

end Definitions

/-! ### Prime Filter Helpers for $\Phi_3^{\sharp}$ and $\Phi_3$ -/

section PrimeFilterHelpers

private theorem mem_primeFilterFrame_hat {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (U : PrimeFilterCarrier A) (t : A) :
    t ∈ (primeFilterFrame A).hat U ↔ ~t ∉ U :=
  PrimeFilterCarrier.mem_hat U t

private theorem mem_primeFilterFrame_hat_iff {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    {U V : PrimeFilterCarrier A} (h : (primeFilterFrame A).hat U = V) (t : A) :
    t ∈ V ↔ ~t ∉ U := by
  rw [← h]
  exact mem_primeFilterFrame_hat U t

private theorem exists_primeFilter_of_disjoint {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (F : Order.PFilter A) (I : Order.Ideal A) (hFI : Disjoint (F : Set A) (I : Set A)) :
    ∃ U : PrimeFilterCarrier A, (F : Set A) ⊆ U ∧ Disjoint (U : Set A) (I : Set A) := by
  obtain ⟨J, hJprime, hIJ, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hFI
  let pair := hJprime.toPrimePair
  refine ⟨⟨pair.F, pair.F_isPrime⟩, ?_, ?_⟩
  · intro x hx
    change x ∈ pair.F
    rw [← SetLike.mem_coe, ← pair.compl_I_eq_F, Set.mem_compl_iff]
    exact Set.disjoint_left.mp hFJ hx
  · exact pair.disjoint.symm.mono_right hIJ

private theorem exists_primeFilter_mem_notMem {A : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma A] {s t : A} (hst : ¬(s ≤ t)) :
    ∃ U : PrimeFilterCarrier A, s ∈ U ∧ t ∉ U := by
  have hdisj :
      Disjoint (Order.PFilter.principal s : Set A) (Order.Ideal.principal t : Set A) := by
    rw [Set.disjoint_left]
    intro z hzs hzt
    rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hzs
    rw [SetLike.mem_coe, Order.Ideal.mem_principal] at hzt
    exact hst (hzs.trans hzt)
  obtain ⟨U, hFU, hUI⟩ :=
    exists_primeFilter_of_disjoint (Order.PFilter.principal s) (Order.Ideal.principal t) hdisj
  exact ⟨U, hFU (Order.PFilter.mem_principal.mpr le_rfl),
    Set.disjoint_right.mp hUI Order.Ideal.mem_principal_self⟩

private theorem one_le_sup_tilde {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hPhi2 : SatisfiesPhi2 A) (s : A) : (1 : A) ≤ s ⊔ ~s := by
  rw [hPhi2.le_iff 1 (s ⊔ ~s), CyclicInvolutiveUnitalDLatticeMagma.one_mul,
    tilde_sup, tilde_tilde, inf_comm (~s) s]
  exact inf_le_left.trans (hPhi2.inf_tilde_le_zero s)

private theorem primeFilter_hat_eq_self {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hPhi2 : SatisfiesPhi2 A) {B : PrimeFilterCarrier A}
    (h1 : (1 : A) ∈ B) (h0 : (zero : A) ∉ B) : (primeFilterFrame A).hat B = B := by
  ext s
  rw [mem_primeFilterFrame_hat]
  refine ⟨fun hns ↦ ?_, fun hs hns ↦ ?_⟩
  · have hsup : s ⊔ ~s ∈ B := B.mem_of_le (one_le_sup_tilde hPhi2 s) h1
    exact ((B.sup_mem_iff s (~s)).mp hsup).resolve_right hns
  · exact h0 (B.mem_of_le (hPhi2.inf_tilde_le_zero s) (B.inf_mem hs hns))

private theorem primeFilter_zero_notMem_of_hat_eq {A : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma A] {U : PrimeFilterCarrier A}
    (h1 : (1 : A) ∈ U) (hhat : (primeFilterFrame A).hat U = U) : (zero : A) ∉ U :=
  (mem_primeFilterFrame_hat_iff hhat 1).mp h1

private theorem exists_primeFilter_mul_split {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    {U : PrimeFilterCarrier A} {a b : A} (hab : a * b ∈ U) :
    ∃ V W : PrimeFilterCarrier A, a ∈ V ∧ b ∈ W ∧ (primeFilterFrame A).R U V W := by
  have hmem : U ∈ canonicalExtensionHom A (a * b) :=
    (mem_canonicalExtensionHom (a * b) U).mpr hab
  rw [(canonicalExtensionHom A).map_mul a b] at hmem
  change U ∈ relevanceFrameMul (primeFilterFrame A) rfl
    (canonicalExtensionHom A a) (canonicalExtensionHom A b) at hmem
  obtain ⟨V, haV, W, hbW, hR⟩ := (mem_relevanceFrameMul (primeFilterFrame A) _ _ _).mp hmem
  exact ⟨V, W, (mem_canonicalExtensionHom a V).mp haV,
    (mem_canonicalExtensionHom b W).mp hbW, hR⟩

private theorem exists_notMem_inf_mul_of_rMin_left {A : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma A] {U V W : PrimeFilterCarrier A}
    (hRMin : (primeFilterFrame A).RMin U V W) {x : A} (hx : x ∉ V) :
    ∃ b ∈ V, ∃ u ∈ W, (b ⊓ x) * u ∉ U := by
  let F_V : Order.PFilter A := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def
      (F := {z : A | ∃ b ∈ V, b ⊓ x ≤ z})
      ⟨⊤, ⊤, V.top_mem, le_top⟩
      (fun z₁ ⟨b₁, hb₁, hz₁⟩ z₂ ⟨b₂, hb₂, hz₂⟩ ↦
        ⟨z₁ ⊓ z₂, ⟨b₁ ⊓ b₂, V.inf_mem hb₁ hb₂,
          le_inf ((inf_le_inf_right x inf_le_left).trans hz₁)
            ((inf_le_inf_right x inf_le_right).trans hz₂)⟩,
          inf_le_left, inf_le_right⟩)
      (fun hzz' ⟨b, hb, hz⟩ ↦ ⟨b, hb, hz.trans hzz'⟩)
  let I_V : Order.Ideal A :=
    { carrier := {z : A | ∃ u ∈ W, z * u ∉ U}
      lower' := fun _ _ hz'z ⟨u, hu, hzu⟩ ↦
        ⟨u, hu, fun hz'u ↦ hzu (U.mem_of_le (mul_le_mul_right hz'z u) hz'u)⟩
      nonempty' := ⟨⊥, ⊤, W.top_mem, by rw [bot_mul]; exact U.bot_notMem⟩
      directed' := fun z₁ ⟨u₁, hu₁, hz₁u₁⟩ z₂ ⟨u₂, hu₂, hz₂u₂⟩ ↦ by
        refine ⟨z₁ ⊔ z₂, ⟨u₁ ⊓ u₂, W.inf_mem hu₁ hu₂, ?_⟩, le_sup_left, le_sup_right⟩
        rw [CyclicInvolutiveUnitalDLatticeMagma.sup_mul, U.sup_mem_iff]
        push Not
        exact ⟨fun h ↦ hz₁u₁ (U.mem_of_le (mul_le_mul_left z₁ inf_le_left) h),
          fun h ↦ hz₂u₂ (U.mem_of_le (mul_le_mul_left z₂ inf_le_right) h)⟩ }
  have hnotDisj : ¬Disjoint (F_V : Set A) (I_V : Set A) := by
    intro hdisj
    obtain ⟨V', hFV', hV'I⟩ := exists_primeFilter_of_disjoint F_V I_V hdisj
    have hV'leV : V' ≤ V := fun b hb ↦ hFV' ⟨b, hb, inf_le_left⟩
    have hRU : (primeFilterFrame A).R U V' W := by
      intro z hz u hu
      by_contra hzu
      exact Set.disjoint_left.mp hV'I hz ⟨u, hu, hzu⟩
    have hEq : V' = V := (hRMin.minimal hRU hV'leV le_rfl).1
    exact hx (hEq ▸ hFV' ⟨⊤, V.top_mem, inf_le_right⟩)
  rw [Set.not_disjoint_iff] at hnotDisj
  obtain ⟨z, ⟨b, hb, hbz⟩, ⟨u, hu, hzu⟩⟩ := hnotDisj
  exact ⟨b, hb, u, hu, fun hmem ↦ hzu (U.mem_of_le (mul_le_mul_right hbz u) hmem)⟩

private theorem exists_notMem_mul_inf_of_rMin_right {A : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma A] {U V W : PrimeFilterCarrier A}
    (hRMin : (primeFilterFrame A).RMin U V W) {x : A} (hx : x ∉ W) :
    ∃ v ∈ V, ∃ c ∈ W, v * (c ⊓ x) ∉ U := by
  let F_W : Order.PFilter A := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def
      (F := {z : A | ∃ c ∈ W, c ⊓ x ≤ z})
      ⟨⊤, ⊤, W.top_mem, le_top⟩
      (fun z₁ ⟨c₁, hc₁, hz₁⟩ z₂ ⟨c₂, hc₂, hz₂⟩ ↦
        ⟨z₁ ⊓ z₂, ⟨c₁ ⊓ c₂, W.inf_mem hc₁ hc₂,
          le_inf ((inf_le_inf_right x inf_le_left).trans hz₁)
            ((inf_le_inf_right x inf_le_right).trans hz₂)⟩,
          inf_le_left, inf_le_right⟩)
      (fun hzz' ⟨c, hc, hz⟩ ↦ ⟨c, hc, hz.trans hzz'⟩)
  let I_W : Order.Ideal A :=
    { carrier := {z : A | ∃ v ∈ V, v * z ∉ U}
      lower' := fun _ _ hz'z ⟨v, hv, hvz⟩ ↦
        ⟨v, hv, fun hvz' ↦ hvz (U.mem_of_le (mul_le_mul_left v hz'z) hvz')⟩
      nonempty' := ⟨⊥, ⊤, V.top_mem, by rw [mul_bot]; exact U.bot_notMem⟩
      directed' := fun z₁ ⟨v₁, hv₁, hv₁z₁⟩ z₂ ⟨v₂, hv₂, hv₂z₂⟩ ↦ by
        refine ⟨z₁ ⊔ z₂, ⟨v₁ ⊓ v₂, V.inf_mem hv₁ hv₂, ?_⟩, le_sup_left, le_sup_right⟩
        rw [CyclicInvolutiveUnitalDLatticeMagma.mul_sup, U.sup_mem_iff]
        push Not
        exact ⟨fun h ↦ hv₁z₁ (U.mem_of_le (mul_le_mul_right inf_le_left z₁) h),
          fun h ↦ hv₂z₂ (U.mem_of_le (mul_le_mul_right inf_le_right z₂) h)⟩ }
  have hnotDisj : ¬Disjoint (F_W : Set A) (I_W : Set A) := by
    intro hdisj
    obtain ⟨W', hFW', hW'I⟩ := exists_primeFilter_of_disjoint F_W I_W hdisj
    have hW'leW : W' ≤ W := fun c hc ↦ hFW' ⟨c, hc, inf_le_left⟩
    have hRU : (primeFilterFrame A).R U V W' := by
      intro v hv z hz
      by_contra hvz
      exact Set.disjoint_left.mp hW'I hz ⟨v, hv, hvz⟩
    have hEq : W' = W := (hRMin.minimal hRU le_rfl hW'leW).2
    exact hx (hEq ▸ hFW' ⟨⊤, W.top_mem, inf_le_right⟩)
  rw [Set.not_disjoint_iff] at hnotDisj
  obtain ⟨z, ⟨c, hc, hcz⟩, ⟨v, hv, hvz⟩⟩ := hnotDisj
  exact ⟨v, hv, c, hc, fun hmem ↦ hvz (U.mem_of_le (mul_le_mul_left v hcz) hmem)⟩

end PrimeFilterHelpers

/-! ### Sharp Lemma 2: Frame Correspondence for $\Phi_3^{\sharp}$ and $\Phi_3$ -/

section Lemma2

private theorem phi3Frame_wk3r3_of_rotate {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hRot : ∀ s t u : A, s * t ≤ ~u → t * u ≤ ~s) (U V W : PrimeFilterCarrier A)
    (hR : (primeFilterFrame A).R U ((primeFilterFrame A).hat V) ((primeFilterFrame A).hat W)) :
    (primeFilterFrame A).R V ((primeFilterFrame A).hat W) ((primeFilterFrame A).hat U) := by
  intro x hx y hy
  by_contra hxyV
  have hnxy : ~(x * y) ∈ (primeFilterFrame A).hat V := by
    rw [mem_primeFilterFrame_hat, tilde_tilde]
    exact hxyV
  have hmemU : ~(x * y) * x ∈ U := hR (~(x * y)) hnxy x hx
  have h1 : x * y ≤ ~(~(x * y)) := by
    rw [tilde_tilde]
  have h2 : y * ~(x * y) ≤ ~x := hRot x y (~(x * y)) h1
  have h3 : ~(x * y) * x ≤ ~y := hRot y (~(x * y)) x h2
  rw [mem_primeFilterFrame_hat] at hy
  exact hy (U.mem_of_le h3 hmemU)

private theorem phi3_rotate_of_wk3r3 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hwk3r3 : ∀ U V W : PrimeFilterCarrier A,
      (primeFilterFrame A).R U ((primeFilterFrame A).hat V) ((primeFilterFrame A).hat W) →
        (primeFilterFrame A).R V ((primeFilterFrame A).hat W) ((primeFilterFrame A).hat U))
    (s t u : A) (hst : s * t ≤ ~u) : t * u ≤ ~s := by
  by_contra hnle
  obtain ⟨V, htuV, hnsV⟩ := exists_primeFilter_mem_notMem hnle
  obtain ⟨W', U', htW', huU', hRV⟩ := exists_primeFilter_mul_split htuV
  let W := (primeFilterFrame A).hat W'
  let U := (primeFilterFrame A).hat U'
  have hW_hat : (primeFilterFrame A).hat W = W' := (primeFilterFrame A).hat_hat W'
  have hU_hat : (primeFilterFrame A).hat U = U' := (primeFilterFrame A).hat_hat U'
  have hR1 : (primeFilterFrame A).R V ((primeFilterFrame A).hat W) ((primeFilterFrame A).hat U)
    := by
    rw [hW_hat, hU_hat]
    exact hRV
  have hR2 := hwk3r3 V W U hR1
  have hR3 := hwk3r3 W U V hR2
  have hsVhat : s ∈ (primeFilterFrame A).hat V := (mem_primeFilterFrame_hat V s).mpr hnsV
  have htWhat : t ∈ (primeFilterFrame A).hat W := by
    rw [hW_hat]
    exact htW'
  have hstU : s * t ∈ U := hR3 s hsVhat t htWhat
  have hnuU : ~u ∈ U := U.mem_of_le hst hstU
  exact (mem_primeFilterFrame_hat_iff hU_hat u).mp huU' hnuU

private theorem phi3Frame_wk3r1_of_maddux {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hMaddux : ∀ s t u v : A, s ⊓ (t * u) ≤ ((s * v) ⊓ t) * u ⊔ t * (u ⊓ ~v))
    (U V W : PrimeFilterCarrier A) (hRMin : (primeFilterFrame A).RMin U V W) :
    (primeFilterFrame A).R V U ((primeFilterFrame A).hat W) := by
  intro s hs v hv
  by_contra hsvV
  rw [mem_primeFilterFrame_hat] at hv
  obtain ⟨t₁, ht₁V, u₁, hu₁W, h1⟩ := exists_notMem_inf_mul_of_rMin_left hRMin hsvV
  obtain ⟨t₂, ht₂V, u₂, hu₂W, h2⟩ := exists_notMem_mul_inf_of_rMin_right hRMin hv
  let t : A := t₁ ⊓ t₂
  let u : A := u₁ ⊓ u₂
  have htV : t ∈ V := V.inf_mem ht₁V ht₂V
  have huW : u ∈ W := W.inf_mem hu₁W hu₂W
  have hstuU : s ⊓ (t * u) ∈ U := U.inf_mem hs (hRMin.r t htV u huW)
  have hleftNotU : ((s * v) ⊓ t) * u ∉ U := by
    intro hmem
    have hle : ((s * v) ⊓ t) * u ≤ (t₁ ⊓ (s * v)) * u₁ :=
      mul_le_mul (le_inf (inf_le_right.trans inf_le_left) inf_le_left) inf_le_left
    exact h1 (U.mem_of_le hle hmem)
  have hrightNotU : t * (u ⊓ ~v) ∉ U := by
    intro hmem
    have hle : t * (u ⊓ ~v) ≤ t₂ * (u₂ ⊓ ~v) :=
      mul_le_mul inf_le_right (inf_le_inf_right (~v) inf_le_right)
    exact h2 (U.mem_of_le hle hmem)
  have hsupU := U.mem_of_le (hMaddux s t u v) hstuU
  rcases (U.sup_mem_iff _ _).mp hsupU with hl | hr
  · exact hleftNotU hl
  · exact hrightNotU hr

private theorem phi3_maddux_of_wk3r1 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hwk3r1 : ∀ U V W : PrimeFilterCarrier A,
      (primeFilterFrame A).RMin U V W →
        (primeFilterFrame A).R V U ((primeFilterFrame A).hat W))
    (s t u v : A) :
    s ⊓ (t * u) ≤ ((s * v) ⊓ t) * u ⊔ t * (u ⊓ ~v) := by
  by_contra hnle
  obtain ⟨U, hInU, hNotU⟩ := exists_primeFilter_mem_notMem hnle
  rw [U.sup_mem_iff] at hNotU
  push Not at hNotU
  obtain ⟨V₀, W₀, htV₀, huW₀, hR₀⟩ := exists_primeFilter_mul_split (U.mem_of_le inf_le_right hInU)
  obtain ⟨V, W, hVV₀, hWW₀, hRMin⟩ := primeFilterFrame_exists_rMin hR₀
  have hRV : (primeFilterFrame A).R V U ((primeFilterFrame A).hat W) := hwk3r1 U V W hRMin
  by_cases hnv : ~v ∈ W
  · exact hNotU.2 (hRMin.r t (hVV₀ htV₀) (u ⊓ ~v) (W.inf_mem (hWW₀ huW₀) hnv))
  · have hvWhat : v ∈ (primeFilterFrame A).hat W := (mem_primeFilterFrame_hat W v).mpr hnv
    have hsvV : s * v ∈ V := hRV s (U.mem_of_le inf_le_left hInU) v hvWhat
    exact hNotU.1 (hRMin.r ((s * v) ⊓ t) (V.inf_mem hsvV (hVV₀ htV₀)) u (hWW₀ huW₀))

private theorem phi3Frame_wk3i1_of_quasi3 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hPhi2 : SatisfiesPhi2 A)
    (hQ3 : ∀ s s' t t' : A, 1 ⊓ (~s' * s) ⊓ (t * ~t') ≤ zero → s * t ≤ (s ⊓ s') * t ⊔ s * (t ⊓ t'))
    (U V W : PrimeFilterCarrier A) (hRMin : (primeFilterFrame A).RMin U V W) :
    ∃ D : PrimeFilterCarrier A,
      D = (primeFilterFrame A).hat D ∧ (primeFilterFrame A).I D ∧
        (primeFilterFrame A).R D ((primeFilterFrame A).hat V) V ∧
        (primeFilterFrame A).R D W ((primeFilterFrame A).hat W) := by
  let Vhat := (primeFilterFrame A).hat V
  let What := (primeFilterFrame A).hat W
  let F₀ : Order.PFilter A := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def
      (F := {q : A | ∃ x ∈ Vhat, ∃ y ∈ V, ∃ z ∈ W, ∃ w ∈ What, 1 ⊓ (x * y) ⊓ (z * w) ≤ q})
      ⟨1, ⊤, Vhat.top_mem, ⊤, V.top_mem, ⊤, W.top_mem, ⊤, What.top_mem,
        inf_le_left.trans inf_le_left⟩
      (fun q₁ ⟨x₁, hx₁, y₁, hy₁, z₁, hz₁, w₁, hw₁, hq₁⟩
          q₂ ⟨x₂, hx₂, y₂, hy₂, z₂, hz₂, w₂, hw₂, hq₂⟩ ↦
        ⟨q₁ ⊓ q₂, ⟨x₁ ⊓ x₂, Vhat.inf_mem hx₁ hx₂, y₁ ⊓ y₂, V.inf_mem hy₁ hy₂,
          z₁ ⊓ z₂, W.inf_mem hz₁ hz₂, w₁ ⊓ w₂, What.inf_mem hw₁ hw₂,
          le_inf
            ((inf_le_inf
              (inf_le_inf_left 1 (mul_le_mul inf_le_left inf_le_left))
              (mul_le_mul inf_le_left inf_le_left)).trans hq₁)
            ((inf_le_inf
              (inf_le_inf_left 1 (mul_le_mul inf_le_right inf_le_right))
              (mul_le_mul inf_le_right inf_le_right)).trans hq₂)⟩,
          inf_le_left, inf_le_right⟩)
      (fun hqq' ⟨x, hx, y, hy, z, hz, w, hw, hq⟩ ↦ ⟨x, hx, y, hy, z, hz, w, hw, hq.trans hqq'⟩)
  have hdisj : Disjoint (F₀ : Set A) (Order.Ideal.principal (zero : A) : Set A) := by
    rw [Set.disjoint_left]
    rintro q ⟨x, hx, y, hy, z, hz, w, hw, hq⟩ hq0
    rw [SetLike.mem_coe, Order.Ideal.mem_principal] at hq0
    have hs'NotV : ~x ∉ V := (mem_primeFilterFrame_hat V x).mp hx
    have ht'NotW : ~w ∉ W := (mem_primeFilterFrame_hat W w).mp hw
    obtain ⟨v₁, hv₁, u₁, hu₁, h1⟩ := exists_notMem_inf_mul_of_rMin_left hRMin hs'NotV
    obtain ⟨v₂, hv₂, u₂, hu₂, h2⟩ := exists_notMem_mul_inf_of_rMin_right hRMin ht'NotW
    let s : A := y ⊓ v₁ ⊓ v₂
    let t : A := z ⊓ u₁ ⊓ u₂
    have hsV : s ∈ V := V.inf_mem (V.inf_mem hy hv₁) hv₂
    have htW : t ∈ W := W.inf_mem (W.inf_mem hz hu₁) hu₂
    have hPrem : 1 ⊓ (~(~x) * s) ⊓ (t * ~(~w)) ≤ zero := by
      rw [tilde_tilde, tilde_tilde]
      exact (inf_le_inf
        (inf_le_inf_left 1 (mul_le_mul_left x (inf_le_left.trans inf_le_left)))
        (mul_le_mul_right (inf_le_left.trans inf_le_left) w)).trans (hq.trans hq0)
    have hConc := hQ3 s (~x) t (~w) hPrem
    have hstU : s * t ∈ U := hRMin.r s hsV t htW
    rcases (U.sup_mem_iff _ _).mp (U.mem_of_le hConc hstU) with hl | hr
    · exact h1 (U.mem_of_le (mul_le_mul
        (inf_le_inf_right (~x) (inf_le_left.trans inf_le_right))
          (inf_le_left.trans inf_le_right)) hl)
    · exact h2 (U.mem_of_le (mul_le_mul
        inf_le_right (inf_le_inf_right (~w) inf_le_right)) hr)
  obtain ⟨D, hFD, hDI⟩ := exists_primeFilter_of_disjoint F₀ (Order.Ideal.principal (zero : A)) hdisj
  have h1D : (1 : A) ∈ D :=
    hFD ⟨⊤, Vhat.top_mem, ⊤, V.top_mem, ⊤, W.top_mem, ⊤, What.top_mem,
      inf_le_left.trans inf_le_left⟩
  have h0D : (zero : A) ∉ D := Set.disjoint_right.mp hDI Order.Ideal.mem_principal_self
  refine ⟨D, (primeFilter_hat_eq_self hPhi2 h1D h0D).symm, h1D, fun x hx y hy ↦ ?_,
    fun z hz w hw ↦ ?_⟩
  · exact hFD ⟨x, hx, y, hy, ⊤, W.top_mem, ⊤, What.top_mem,
      inf_le_left.trans inf_le_right⟩
  · exact hFD ⟨⊤, Vhat.top_mem, ⊤, V.top_mem, z, hz, w, hw, inf_le_right⟩

private theorem phi3_quasi3_of_wk3i1 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hwk3i1 : ∀ U V W : PrimeFilterCarrier A,
      (primeFilterFrame A).RMin U V W →
        ∃ D : PrimeFilterCarrier A,
          D = (primeFilterFrame A).hat D ∧ (primeFilterFrame A).I D ∧
            (primeFilterFrame A).R D ((primeFilterFrame A).hat V) V ∧
            (primeFilterFrame A).R D W ((primeFilterFrame A).hat W))
    (s s' t t' : A) (h0 : 1 ⊓ (~s' * s) ⊓ (t * ~t') ≤ zero) :
    s * t ≤ (s ⊓ s') * t ⊔ s * (t ⊓ t') := by
  by_contra hnle
  obtain ⟨U, hstU, hNotU⟩ := exists_primeFilter_mem_notMem hnle
  rw [U.sup_mem_iff] at hNotU
  push Not at hNotU
  obtain ⟨V₀, W₀, hsV₀, htW₀, hR₀⟩ := exists_primeFilter_mul_split hstU
  obtain ⟨V, W, hVV₀, hWW₀, hRMin⟩ := primeFilterFrame_exists_rMin hR₀
  have hsV : s ∈ V := hVV₀ hsV₀
  have htW : t ∈ W := hWW₀ htW₀
  have hs'NotV : s' ∉ V := fun hs'V ↦
    hNotU.1 (hRMin.r (s ⊓ s') (V.inf_mem hsV hs'V) t htW)
  have ht'NotW : t' ∉ W := fun ht'W ↦
    hNotU.2 (hRMin.r s hsV (t ⊓ t') (W.inf_mem htW ht'W))
  obtain ⟨D, hhatD, h1D, hRDV, hRDW⟩ := hwk3i1 U V W hRMin
  have hns' : ~s' ∈ (primeFilterFrame A).hat V :=
    (mem_primeFilterFrame_hat V (~s')).mpr (by rwa [tilde_tilde])
  have hnt' : ~t' ∈ (primeFilterFrame A).hat W :=
    (mem_primeFilterFrame_hat W (~t')).mpr (by rwa [tilde_tilde])
  have hInD : 1 ⊓ (~s' * s) ⊓ (t * ~t') ∈ D :=
    D.inf_mem (D.inf_mem h1D (hRDV (~s') hns' s hsV)) (hRDW t htW (~t') hnt')
  exact primeFilter_zero_notMem_of_hat_eq h1D hhatD.symm (D.mem_of_le h0 hInD)

private theorem r_self_right_iff_r_hat {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hPhi2F : SatisfiesPhi2Frame (primeFilterFrame A))
    (hwk3r3 : ∀ U V W : PrimeFilterCarrier A,
      (primeFilterFrame A).R U ((primeFilterFrame A).hat V) ((primeFilterFrame A).hat W) →
        (primeFilterFrame A).R V ((primeFilterFrame A).hat W) ((primeFilterFrame A).hat U))
    {U D : PrimeFilterCarrier A} (hhatD : D = (primeFilterFrame A).hat D)
    (hID : (primeFilterFrame A).I D) :
    (primeFilterFrame A).R U D U ↔
      (primeFilterFrame A).R D U ((primeFilterFrame A).hat U) := by
  have ⟨_, hw2r1, _, _⟩ := (satisfiesPhi2Frame_iff (primeFilterFrame A)).mp hPhi2F
  refine ⟨fun hR ↦ ?_, fun hR ↦ hw2r1 D U hID hhatD.symm hR⟩
  have hR' : (primeFilterFrame A).R U ((primeFilterFrame A).hat D)
      ((primeFilterFrame A).hat ((primeFilterFrame A).hat U)) := by
    rw [← hhatD, (primeFilterFrame A).hat_hat U]
    exact hR
  have hR'' := hwk3r3 U D ((primeFilterFrame A).hat U) hR'
  rwa [(primeFilterFrame A).hat_hat U] at hR''

private theorem r_self_left_iff_r_hat {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hPhi2F : SatisfiesPhi2Frame (primeFilterFrame A))
    (hwk3r3 : ∀ U V W : PrimeFilterCarrier A,
      (primeFilterFrame A).R U ((primeFilterFrame A).hat V) ((primeFilterFrame A).hat W) →
        (primeFilterFrame A).R V ((primeFilterFrame A).hat W) ((primeFilterFrame A).hat U))
    {U D : PrimeFilterCarrier A} (hhatD : D = (primeFilterFrame A).hat D)
    (hID : (primeFilterFrame A).I D) :
    (primeFilterFrame A).R U U D ↔
      (primeFilterFrame A).R D ((primeFilterFrame A).hat U) U := by
  have ⟨_, _, hw2r2, _⟩ := (satisfiesPhi2Frame_iff (primeFilterFrame A)).mp hPhi2F
  refine ⟨fun hR ↦ ?_, fun hR ↦ ?_⟩
  · have hR' : (primeFilterFrame A).R U ((primeFilterFrame A).hat ((primeFilterFrame A).hat U))
        ((primeFilterFrame A).hat D) := by
      rw [← hhatD, (primeFilterFrame A).hat_hat U]
      exact hR
    have hR'' := hwk3r3 U ((primeFilterFrame A).hat U) D hR'
    have hR''' := hwk3r3 ((primeFilterFrame A).hat U) D U hR''
    rwa [(primeFilterFrame A).hat_hat U] at hR'''
  · have hR' : (primeFilterFrame A).R D ((primeFilterFrame A).hat U)
        ((primeFilterFrame A).hat ((primeFilterFrame A).hat U)) := by
      rwa [(primeFilterFrame A).hat_hat U]
    have h := hw2r2 D ((primeFilterFrame A).hat U) hID hhatD.symm hR'
    rwa [(primeFilterFrame A).hat_hat U] at h

private theorem phi3Frame_wk3i2_of_ineq4 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hPhi2F : SatisfiesPhi2Frame (primeFilterFrame A))
    (hwk3r3 : ∀ U V W : PrimeFilterCarrier A,
      (primeFilterFrame A).R U ((primeFilterFrame A).hat V) ((primeFilterFrame A).hat W) →
        (primeFilterFrame A).R V ((primeFilterFrame A).hat W) ((primeFilterFrame A).hat U))
    (hIneq4 : ∀ s t u : A, 1 ⊓ s ⊓ ((t * u) * ~(((s ⊓ 1) * t) * u)) ≤ zero)
    (U V W D : PrimeFilterCarrier A) (hhatD : D = (primeFilterFrame A).hat D)
    (hID : (primeFilterFrame A).I D) (hRUDU : (primeFilterFrame A).R U D U)
    (hRMin : (primeFilterFrame A).RMin U V W) :
    (primeFilterFrame A).R V D V := by
  have hRDU : (primeFilterFrame A).R D U ((primeFilterFrame A).hat U) :=
    (r_self_right_iff_r_hat hPhi2F hwk3r3 hhatD hID).mp hRUDU
  intro s hs t ht
  by_contra hstV
  have hs1tNotV : (s ⊓ 1) * t ∉ V := fun hmem ↦
    hstV (V.mem_of_le (mul_le_mul_right inf_le_left t) hmem)
  obtain ⟨b, hbV, u, huW, hNotU⟩ := exists_notMem_inf_mul_of_rMin_left hRMin hs1tNotV
  let t₁ : A := b ⊓ t
  have ht₁V : t₁ ∈ V := V.inf_mem hbV ht
  have hle_b : (s ⊓ 1) * t₁ ≤ b := by
    calc
      (s ⊓ 1) * t₁ ≤ 1 * b := mul_le_mul inf_le_right inf_le_left
      _ = b := CyclicInvolutiveUnitalDLatticeMagma.one_mul b
  have hle_s1t : (s ⊓ 1) * t₁ ≤ (s ⊓ 1) * t := mul_le_mul_left (s ⊓ 1) inf_le_right
  have hNotU' : ((s ⊓ 1) * t₁) * u ∉ U := fun hmem ↦
    hNotU (U.mem_of_le (mul_le_mul_right (le_inf hle_b hle_s1t) u) hmem)
  have hnegUhat : ~(((s ⊓ 1) * t₁) * u) ∈ (primeFilterFrame A).hat U := by
    rw [mem_primeFilterFrame_hat, tilde_tilde]
    exact hNotU'
  have hInD : 1 ⊓ s ⊓ ((t₁ * u) * ~(((s ⊓ 1) * t₁) * u)) ∈ D :=
    D.inf_mem (D.inf_mem hID hs)
      (hRDU (t₁ * u) (hRMin.r t₁ ht₁V u huW) (~(((s ⊓ 1) * t₁) * u)) hnegUhat)
  exact primeFilter_zero_notMem_of_hat_eq hID hhatD.symm (D.mem_of_le (hIneq4 s t₁ u) hInD)

private theorem phi3_ineq4_of_wk3i2 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hPhi2 : SatisfiesPhi2 A) (hPhi2F : SatisfiesPhi2Frame (primeFilterFrame A))
    (hwk3i2 : ∀ U V W D : PrimeFilterCarrier A,
      D = (primeFilterFrame A).hat D → (primeFilterFrame A).I D →
        (primeFilterFrame A).R U D U → (primeFilterFrame A).RMin U V W →
        (primeFilterFrame A).R V D V)
    (s t u : A) :
    1 ⊓ s ⊓ ((t * u) * ~(((s ⊓ 1) * t) * u)) ≤ zero := by
  have ⟨_, hw2r1, _, hw2r3⟩ := (satisfiesPhi2Frame_iff (primeFilterFrame A)).mp hPhi2F
  by_contra hnle
  obtain ⟨D, hInD, h0D⟩ := exists_primeFilter_mem_notMem hnle
  have h1D : (1 : A) ∈ D := D.mem_of_le (inf_le_left.trans inf_le_left) hInD
  have hsD : s ∈ D := D.mem_of_le (inf_le_left.trans inf_le_right) hInD
  have hhatD : D = (primeFilterFrame A).hat D := (primeFilter_hat_eq_self hPhi2 h1D h0D).symm
  obtain ⟨U₀, U'₀, htuU₀, hnegU'₀, hR₀⟩ :=
    exists_primeFilter_mul_split (D.mem_of_le inf_le_right hInD)
  obtain ⟨U, U', hUU₀, hU'U'₀, hRMinD⟩ := primeFilterFrame_exists_rMin hR₀
  have hUeq : U = (primeFilterFrame A).hat U' := hw2r3 D U U' h1D hhatD.symm hRMinD
  have hUhat : (primeFilterFrame A).hat U = U' := by
    rw [hUeq]
    exact (primeFilterFrame A).hat_hat U'
  have hNotU : ((s ⊓ 1) * t) * u ∉ U := by
    have hmem : ~(((s ⊓ 1) * t) * u) ∈ (primeFilterFrame A).hat U := by
      rw [hUhat]
      exact hU'U'₀ hnegU'₀
    rw [mem_primeFilterFrame_hat, tilde_tilde] at hmem
    exact hmem
  have hRDUhat : (primeFilterFrame A).R D U ((primeFilterFrame A).hat U) := by
    rw [hUhat]
    exact hRMinD.r
  have hRUDU : (primeFilterFrame A).R U D U := hw2r1 D U h1D hhatD.symm hRDUhat
  obtain ⟨V₀, W₀, htV₀, huW₀, hR₁⟩ := exists_primeFilter_mul_split (hUU₀ htuU₀)
  obtain ⟨V, W, hVV₀, hWW₀, hRMinU⟩ := primeFilterFrame_exists_rMin hR₁
  have hRVDV : (primeFilterFrame A).R V D V := hwk3i2 U V W D hhatD h1D hRUDU hRMinU
  have hs1tV : (s ⊓ 1) * t ∈ V := hRVDV (s ⊓ 1) (D.inf_mem hsD h1D) t (hVV₀ htV₀)
  exact hNotU (hRMinU.r ((s ⊓ 1) * t) hs1tV u (hWW₀ huW₀))

private theorem phi3Frame_wk3i3_of_ineq5 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hPhi2F : SatisfiesPhi2Frame (primeFilterFrame A))
    (hwk3r3 : ∀ U V W : PrimeFilterCarrier A,
      (primeFilterFrame A).R U ((primeFilterFrame A).hat V) ((primeFilterFrame A).hat W) →
        (primeFilterFrame A).R V ((primeFilterFrame A).hat W) ((primeFilterFrame A).hat U))
    (hIneq5 : ∀ s t u : A, 1 ⊓ u ⊓ (~(s * (t * (u ⊓ 1))) * (s * t)) ≤ zero)
    (U V W D : PrimeFilterCarrier A) (hhatD : D = (primeFilterFrame A).hat D)
    (hID : (primeFilterFrame A).I D) (hRaad : (primeFilterFrame A).R U U D)
    (hRMin : (primeFilterFrame A).RMin U V W) :
    (primeFilterFrame A).R W W D := by
  have hRDU : (primeFilterFrame A).R D ((primeFilterFrame A).hat U) U :=
    (r_self_left_iff_r_hat hPhi2F hwk3r3 hhatD hID).mp hRaad
  intro t ht u hu
  by_contra htuW
  have htu1NotW : t * (u ⊓ 1) ∉ W := fun hmem ↦
    htuW (W.mem_of_le (mul_le_mul_left t inf_le_left) hmem)
  obtain ⟨v, hvV, c, hcW, hNotU⟩ := exists_notMem_mul_inf_of_rMin_right hRMin htu1NotW
  let t₁ : A := c ⊓ t
  have ht₁W : t₁ ∈ W := W.inf_mem hcW ht
  have hle_c : t₁ * (u ⊓ 1) ≤ c := by
    calc
      t₁ * (u ⊓ 1) ≤ c * 1 := mul_le_mul inf_le_left inf_le_right
      _ = c := CyclicInvolutiveUnitalDLatticeMagma.mul_one c
  have hle_tu1 : t₁ * (u ⊓ 1) ≤ t * (u ⊓ 1) := mul_le_mul_right inf_le_right (u ⊓ 1)
  have hNotU' : v * (t₁ * (u ⊓ 1)) ∉ U := fun hmem ↦
    hNotU (U.mem_of_le (mul_le_mul_left v (le_inf hle_c hle_tu1)) hmem)
  have hnegUhat : ~(v * (t₁ * (u ⊓ 1))) ∈ (primeFilterFrame A).hat U := by
    rw [mem_primeFilterFrame_hat, tilde_tilde]
    exact hNotU'
  have hInD : 1 ⊓ u ⊓ (~(v * (t₁ * (u ⊓ 1))) * (v * t₁)) ∈ D :=
    D.inf_mem (D.inf_mem hID hu)
      (hRDU (~(v * (t₁ * (u ⊓ 1)))) hnegUhat (v * t₁) (hRMin.r v hvV t₁ ht₁W))
  exact primeFilter_zero_notMem_of_hat_eq hID hhatD.symm (D.mem_of_le (hIneq5 v t₁ u) hInD)

private theorem phi3_ineq5_of_wk3i3 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hPhi2 : SatisfiesPhi2 A) (hPhi2F : SatisfiesPhi2Frame (primeFilterFrame A))
    (hwk3i3 : ∀ U V W D : PrimeFilterCarrier A,
      D = (primeFilterFrame A).hat D → (primeFilterFrame A).I D →
        (primeFilterFrame A).R U U D → (primeFilterFrame A).RMin U V W →
        (primeFilterFrame A).R W W D)
    (s t u : A) :
    1 ⊓ u ⊓ (~(s * (t * (u ⊓ 1))) * (s * t)) ≤ zero := by
  have ⟨_, _, hw2r2, hw2r3⟩ := (satisfiesPhi2Frame_iff (primeFilterFrame A)).mp hPhi2F
  by_contra hnle
  obtain ⟨D, hInD, h0D⟩ := exists_primeFilter_mem_notMem hnle
  have h1D : (1 : A) ∈ D := D.mem_of_le (inf_le_left.trans inf_le_left) hInD
  have huD : u ∈ D := D.mem_of_le (inf_le_left.trans inf_le_right) hInD
  have hhatD : D = (primeFilterFrame A).hat D := (primeFilter_hat_eq_self hPhi2 h1D h0D).symm
  obtain ⟨U'₀, U₀, hnegU'₀, hstU₀, hR₀⟩ :=
    exists_primeFilter_mul_split (D.mem_of_le inf_le_right hInD)
  obtain ⟨U', U, hU'U'₀, hUU₀, hRMinD⟩ := primeFilterFrame_exists_rMin hR₀
  have hU'eq : U' = (primeFilterFrame A).hat U := hw2r3 D U' U h1D hhatD.symm hRMinD
  have hNotU : s * (t * (u ⊓ 1)) ∉ U := by
    have hmem : ~(s * (t * (u ⊓ 1))) ∈ (primeFilterFrame A).hat U := by
      rw [← hU'eq]
      exact hU'U'₀ hnegU'₀
    rw [mem_primeFilterFrame_hat, tilde_tilde] at hmem
    exact hmem
  have hRDUhat : (primeFilterFrame A).R D ((primeFilterFrame A).hat U) U := by
    rw [← hU'eq]
    exact hRMinD.r
  have hRUUD : (primeFilterFrame A).R U U D := by
    have hRDUhat' : (primeFilterFrame A).R D ((primeFilterFrame A).hat U)
        ((primeFilterFrame A).hat ((primeFilterFrame A).hat U)) := by
      rwa [(primeFilterFrame A).hat_hat U]
    have h := hw2r2 D ((primeFilterFrame A).hat U) h1D hhatD.symm hRDUhat'
    rwa [(primeFilterFrame A).hat_hat U] at h
  obtain ⟨V₀, W₀, hsV₀, htW₀, hR₁⟩ := exists_primeFilter_mul_split (hUU₀ hstU₀)
  obtain ⟨V, W, hVV₀, hWW₀, hRMinU⟩ := primeFilterFrame_exists_rMin hR₁
  have hRWWD : (primeFilterFrame A).R W W D := hwk3i3 U V W D hhatD h1D hRUUD hRMinU
  have htu1W : t * (u ⊓ 1) ∈ W := hRWWD t (hWW₀ htW₀) (u ⊓ 1) (D.inf_mem huD h1D)
  exact hNotU (hRMinU.r s (hVV₀ hsV₀) (t * (u ⊓ 1)) htu1W)

/-- **Sharp Lemma 2** (`lem:phi3frame`, `main.tex:572-585`): a bounded cyclic involutive unital
$d\ell$-magma `A` satisfies $\Phi_3^{\sharp}$ if and only if `primeFilterFrame A` satisfies the
five frame conditions of `SatisfiesPhi3Frame`. -/
theorem satisfiesPhi3Sharp_iff_satisfiesPhi3Frame (A : Type u)
    [CyclicInvolutiveUnitalDLatticeMagma A] :
    SatisfiesPhi3Sharp A ↔ SatisfiesPhi3Frame (primeFilterFrame A) := by
  refine ⟨fun h ↦ ?_, fun hF ↦ ?_⟩
  · have hPhi2F := (satisfiesPhi2_iff_satisfiesPhi2Frame A).mp h.1
    have hwk3r3 := phi3Frame_wk3r3_of_rotate h.2.1
    exact ⟨hPhi2F,
      phi3Frame_wk3r1_of_maddux h.2.2.1,
      hwk3r3,
      phi3Frame_wk3i1_of_quasi3 h.1 h.2.2.2.1,
      phi3Frame_wk3i2_of_ineq4 hPhi2F hwk3r3 h.2.2.2.2.1,
      phi3Frame_wk3i3_of_ineq5 hPhi2F hwk3r3 h.2.2.2.2.2⟩
  · have hPhi2 := (satisfiesPhi2_iff_satisfiesPhi2Frame A).mpr hF.1
    exact ⟨hPhi2,
      phi3_rotate_of_wk3r3 hF.2.2.1,
      phi3_maddux_of_wk3r1 hF.2.1,
      phi3_quasi3_of_wk3i1 hF.2.2.2.1,
      phi3_ineq4_of_wk3i2 hPhi2 hF.1 hF.2.2.2.2.1,
      phi3_ineq5_of_wk3i3 hPhi2 hF.1 hF.2.2.2.2.2⟩

private theorem r_self_right_of_rMin_left {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hF : SatisfiesPhi3Frame (primeFilterFrame A)) {U D E : PrimeFilterCarrier A}
    (hhatD : D = (primeFilterFrame A).hat D) (hID : (primeFilterFrame A).I D)
    (hRMin : (primeFilterFrame A).RMin U D E) :
    E = U ∧ (primeFilterFrame A).R U D U := by
  have ⟨_, _, _, hw2r3⟩ := (satisfiesPhi2Frame_iff (primeFilterFrame A)).mp hF.1
  have hUleE : U ≤ E := fun e he ↦ by
    have h := hRMin.r 1 hID e he
    rwa [CyclicInvolutiveUnitalDLatticeMagma.one_mul] at h
  have hRDUhat : (primeFilterFrame A).R D U ((primeFilterFrame A).hat E) := hF.wk3r1 hRMin
  obtain ⟨U₁, E₁, hU₁U, hE₁Ehat, hRMinD⟩ := primeFilterFrame_exists_rMin hRDUhat
  have hU₁eq : U₁ = (primeFilterFrame A).hat E₁ := hw2r3 D U₁ E₁ hID hhatD.symm hRMinD
  have hEleU₁ : E ≤ U₁ := by
    have h := ((primeFilterFrame A).hat_anti E₁ ((primeFilterFrame A).hat E)).mp hE₁Ehat
    rwa [(primeFilterFrame A).hat_hat E, ← hU₁eq] at h
  have hEU : E = U := le_antisymm (hEleU₁.trans hU₁U) hUleE
  refine ⟨hEU, ?_⟩
  have hR := hRMin.r
  rwa [hEU] at hR

private theorem r_self_left_of_rMin_right {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hF : SatisfiesPhi3Frame (primeFilterFrame A)) {U E D : PrimeFilterCarrier A}
    (hhatD : D = (primeFilterFrame A).hat D) (hID : (primeFilterFrame A).I D)
    (hRMin : (primeFilterFrame A).RMin U E D) :
    E = U ∧ (primeFilterFrame A).R U U D := by
  have ⟨_, _, _, hw2r3⟩ := (satisfiesPhi2Frame_iff (primeFilterFrame A)).mp hF.1
  have hUleE : U ≤ E := fun e he ↦ by
    have h := hRMin.r e he 1 hID
    rwa [CyclicInvolutiveUnitalDLatticeMagma.mul_one] at h
  have hREUhat : (primeFilterFrame A).R E U ((primeFilterFrame A).hat D) := hF.wk3r1 hRMin
  have hDUhatE : (primeFilterFrame A).R D ((primeFilterFrame A).hat E) U := by
    have h1 : (primeFilterFrame A).R E ((primeFilterFrame A).hat ((primeFilterFrame A).hat U))
        ((primeFilterFrame A).hat D) := by
      rwa [(primeFilterFrame A).hat_hat U]
    have h2 := hF.wk3r3 h1
    have h3 := hF.wk3r3 h2
    rwa [(primeFilterFrame A).hat_hat U] at h3
  obtain ⟨E₁, U₃, hE₁Ehat, hU₃U, hRMinD⟩ := primeFilterFrame_exists_rMin hDUhatE
  have hE₁eq : E₁ = (primeFilterFrame A).hat U₃ := hw2r3 D E₁ U₃ hID hhatD.symm hRMinD
  have hEleU : E ≤ U := by
    have h1 := ((primeFilterFrame A).hat_anti E₁ ((primeFilterFrame A).hat E)).mp hE₁Ehat
    rw [(primeFilterFrame A).hat_hat E] at h1
    have h2 : (primeFilterFrame A).hat E₁ ≤ U := by
      rw [hE₁eq, (primeFilterFrame A).hat_hat U₃]
      exact hU₃U
    exact h1.trans h2
  have hEU : E = U := le_antisymm hEleU hUleE
  refine ⟨hEU, ?_⟩
  have hR := hRMin.r
  rwa [hEU] at hR

/-- Right-to-left implication of **Lemma 2** (`lem:phi3frame`, `main.tex:572-585`): if
`primeFilterFrame A` satisfies `SatisfiesPhi3Frame`, then `A` satisfies the literal first-order
theory $\Phi_3$. -/
theorem satisfiesPhi3_of_satisfiesPhi3Frame (A : Type u)
    [CyclicInvolutiveUnitalDLatticeMagma A]
    (hF : SatisfiesPhi3Frame (primeFilterFrame A)) :
    SatisfiesPhi3 A := by
  have hSharp := (satisfiesPhi3Sharp_iff_satisfiesPhi3Frame A).mpr hF
  have hPhi2 := hSharp.1
  refine ⟨hPhi2, hSharp.2.1, hSharp.2.2.1, hSharp.2.2.2.1, ?_, ?_⟩
  · intro s t u h0
    by_contra hnle
    obtain ⟨U, hInU, hNotU⟩ := exists_primeFilter_mem_notMem hnle
    obtain ⟨D₀, E₀, hs1D₀, htuE₀, hR₀⟩ := exists_primeFilter_mul_split hInU
    obtain ⟨D, E, hDD₀, hEE₀, hRMinD⟩ := primeFilterFrame_exists_rMin hR₀
    have hs1D : s ⊓ 1 ∈ D := hDD₀ hs1D₀
    have h1D : (1 : A) ∈ D := D.mem_of_le inf_le_right hs1D
    have h0D : (zero : A) ∉ D := by
      intro hzeroD
      have hbot : (⊥ : A) ∈ D := by
        rw [← h0, inf_comm 1 s]
        exact D.inf_mem hs1D hzeroD
      exact D.bot_notMem hbot
    have hhatD : D = (primeFilterFrame A).hat D := (primeFilter_hat_eq_self hPhi2 h1D h0D).symm
    obtain ⟨hEU, hRUDU⟩ := r_self_right_of_rMin_left hF hhatD h1D hRMinD
    obtain ⟨V₀, W₀, htV₀, huW₀, hR₁⟩ := exists_primeFilter_mul_split (hEU ▸ hEE₀ htuE₀)
    obtain ⟨V, W, hVV₀, hWW₀, hRMinU⟩ := primeFilterFrame_exists_rMin hR₁
    have hRVDV : (primeFilterFrame A).R V D V := hF.wk3i2 hhatD h1D hRUDU hRMinU
    exact hNotU (hRMinU.r ((s ⊓ 1) * t) (hRVDV (s ⊓ 1) hs1D t (hVV₀ htV₀)) u (hWW₀ huW₀))
  · intro s t u h0
    by_contra hnle
    obtain ⟨U, hInU, hNotU⟩ := exists_primeFilter_mem_notMem hnle
    obtain ⟨E₀, D₀, hstE₀, hu1D₀, hR₀⟩ := exists_primeFilter_mul_split hInU
    obtain ⟨E, D, hEE₀, hDD₀, hRMinD⟩ := primeFilterFrame_exists_rMin hR₀
    have hu1D : u ⊓ 1 ∈ D := hDD₀ hu1D₀
    have h1D : (1 : A) ∈ D := D.mem_of_le inf_le_right hu1D
    have h0D : (zero : A) ∉ D := by
      intro hzeroD
      have hbot : (⊥ : A) ∈ D := by
        rw [← h0, inf_comm 1 u]
        exact D.inf_mem hu1D hzeroD
      exact D.bot_notMem hbot
    have hhatD : D = (primeFilterFrame A).hat D := (primeFilter_hat_eq_self hPhi2 h1D h0D).symm
    obtain ⟨hEU, hRUUD⟩ := r_self_left_of_rMin_right hF hhatD h1D hRMinD
    obtain ⟨V₀, W₀, hsV₀, htW₀, hR₁⟩ := exists_primeFilter_mul_split (hEU ▸ hEE₀ hstE₀)
    obtain ⟨V, W, hVV₀, hWW₀, hRMinU⟩ := primeFilterFrame_exists_rMin hR₁
    have hRWWD : (primeFilterFrame A).R W W D := hF.wk3i3 hhatD h1D hRUUD hRMinU
    exact hNotU (hRMinU.r s (hVV₀ hsV₀) (t * (u ⊓ 1)) (hRWWD t (hWW₀ htW₀) (u ⊓ 1) hu1D))

/-- Every algebra satisfying $\Phi_3^{\sharp}$ also satisfies literal $\Phi_3$. -/
theorem SatisfiesPhi3Sharp.toSatisfiesPhi3 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (h : SatisfiesPhi3Sharp A) : SatisfiesPhi3 A :=
  satisfiesPhi3_of_satisfiesPhi3Frame A ((satisfiesPhi3Sharp_iff_satisfiesPhi3Frame A).mp h)

end Lemma2

/-! ### Theorem 2 Soundness: $\mathsf{wkRA}_3 \implies \mathrm{frame}(\Phi_3)$ -/

section Theorem2Soundness

private theorem diag_label_eq_of_consistent {F : Type u} {ℱ : RelevanceFrame F}
    {N : FrameNetwork ℱ} (hCons : N.IsConsistent) {x₀ y₀ : N.nodes} {U : F}
    (hIU : ℱ.I U) (hhatU : ℱ.hat U = U) (hLabel : N.label x₀ y₀ = U) :
    N.label x₀ x₀ = U := by
  let _ : PartialOrder F := ℱ.toPartialOrder
  let B : F := N.label x₀ x₀
  have hR1 : ℱ.R U B U := by
    have htri := hCons.tri_R x₀ y₀ x₀
    rwa [hLabel] at htri
  have hR2 : ℱ.R B U U := by
    have htri := hCons.tri_R x₀ x₀ y₀
    rwa [hCons.label_symm y₀ x₀, hLabel, hhatU] at htri
  have hUleB : U ≤ B := (ℱ.le_iff_exists_I_right U B).mpr ⟨U, hIU, hR1⟩
  have hBleU : B ≤ U := (ℱ.le_iff_exists_I_left B U).mpr ⟨U, hIU, hR2⟩
  exact le_antisymm hBleU hUleB

private theorem pair_subnetwork_withinPebbleBound_three {F : Type u} {ℱ : RelevanceFrame F}
    (N : FrameNetwork ℱ) (x y : N.nodes) :
    WithinPebbleBound 3 (N.subnetwork ({x, y} : Set N.nodes)) := by
  classical
  rw [show (3 : WithTop ℕ) = ((3 : ℕ) : WithTop ℕ) from rfl, withinPebbleBound_coe_iff]
  let S : Finset N.nodes := {x, y}
  let e : (N.subnetwork ({x, y} : Set N.nodes)).nodes ≃ S :=
    { toFun z := ⟨z.1, Finset.mem_insert.mpr (by
        rcases z.2 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Finset.mem_singleton.mpr h2))⟩
      invFun z := ⟨z.1, by
        rcases Finset.mem_insert.mp z.2 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Finset.mem_singleton.mp h2)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let instFin : Fintype (N.subnetwork ({x, y} : Set N.nodes)).nodes :=
    Fintype.ofEquiv S e.symm
  refine ⟨instFin, ?_⟩
  rw [Fintype.card_congr e, Fintype.card_coe]
  exact Nat.lt_succ_of_le Finset.card_le_two

private theorem singleton_subnetwork_withinPebbleBound_three {F : Type u} {ℱ : RelevanceFrame F}
    (N : FrameNetwork ℱ) (x : N.nodes) :
    WithinPebbleBound 3 (N.subnetwork ({x} : Set N.nodes)) := by
  have h := pair_subnetwork_withinPebbleBound_three N x x
  rwa [Set.pair_eq_singleton] at h

private theorem pebbleGame3_step_of_inf {F : Type u} {ℱ : RelevanceFrame F}
    {N : FrameNetwork ℱ} (hInf : ExistsWinsPebbleFrameGameInf ℱ 3 N) :
    PebbleFrameGameStep ℱ 3 (ExistsWinsPebbleFrameGameInf ℱ 3) N := by
  rw [existsWinsPebbleFrameGameInf_iff] at hInf
  obtain ⟨P, hPN, hP⟩ := hInf
  have hStep := hP N hPN
  rw [pebbleFrameGameStep_iff] at hStep ⊢
  obtain ⟨hCons, hMove⟩ := hStep
  refine ⟨hCons, fun N' ι hB x y a b hRMin ↦ ?_⟩
  obtain ⟨M', f, z, hxz, hzy, hPM'⟩ := hMove N' ι hB x y a b hRMin
  exact ⟨M', f, z, hxz, hzy, (existsWinsPebbleFrameGameInf_iff ℱ 3 M').mpr ⟨P, hPM', hP⟩⟩

private theorem rMin_self_hat_of_r {F : Type u} (ℱ : RelevanceFrame F)
    (hPhi2F : SatisfiesPhi2Frame ℱ)
    (hMin : let _ : PartialOrder F := ℱ.toPartialOrder
      ∀ a b c : F, ℱ.R a b c → ∃ b' c' : F, b' ≤ b ∧ c' ≤ c ∧ ℱ.RMin a b' c')
    {d a : F} (hId : ℱ.I d) (hhatD : d = ℱ.hat d) (hR : ℱ.R d a (ℱ.hat a)) :
    ℱ.RMin d a (ℱ.hat a) := by
  let _ : PartialOrder F := ℱ.toPartialOrder
  have ⟨_, _, _, hw2r3⟩ := (satisfiesPhi2Frame_iff ℱ).mp hPhi2F
  obtain ⟨a', c', ha'a, hc'a, hRMin⟩ := hMin d a (ℱ.hat a) hR
  have ha'eq : a' = ℱ.hat c' := hw2r3 d a' c' hId hhatD.symm hRMin
  have halea' : a ≤ a' := by
    have h := (ℱ.hat_anti c' (ℱ.hat a)).mp hc'a
    rwa [ℱ.hat_hat a, ← ha'eq] at h
  have haa' : a' = a := le_antisymm ha'a halea'
  have hca' : c' = ℱ.hat a := by
    have h := congrArg ℱ.hat ha'eq
    rw [ℱ.hat_hat c', haa'] at h
    exact h.symm
  rwa [haa', hca'] at hRMin

/-- Frame soundness for $G^3(\mathcal{F})$ (`theo:wk2`, `main.tex:605-608`): if $\exists$ has a
winning strategy in the $\omega$-round $3$-pebble frame game $G^3(\mathcal{F})$ on a relevance
frame $\mathcal{F}$ admitting minimal witnesses, then $\mathcal{F}$ satisfies all five frame
conditions of `SatisfiesPhi3Frame`. -/
theorem satisfiesPhi3Frame_of_existsWins_three {F : Type u} (ℱ : RelevanceFrame F)
    (hMin : let _ : PartialOrder F := ℱ.toPartialOrder
      ∀ a b c : F, ℱ.R a b c → ∃ b' c' : F, b' ≤ b ∧ c' ≤ c ∧ ℱ.RMin a b' c')
    (hWin : ExistsWinsPebbleFrameGame ℱ 3 ⊤) :
    SatisfiesPhi3Frame ℱ := by
  let _ : PartialOrder F := ℱ.toPartialOrder
  have hPhi2F : SatisfiesPhi2Frame ℱ :=
    (existsWinsPebbleFrameGame_two_iff_satisfiesPhi2Frame ℱ hMin).mp
      (hWin.mono_pebbles (by decide : (2 : WithTop ℕ) ≤ 3))
  have ⟨_, hw2r1, hw2r2, _⟩ := (satisfiesPhi2Frame_iff ℱ).mp hPhi2F
  rw [existsWinsPebbleFrameGame_omega_iff] at hWin
  have hwk3r1 : ∀ a b c : F, ℱ.RMin a b c → ℱ.R b a (ℱ.hat c) := by
    intro a b c hRMin
    obtain ⟨N₀, x₀, y₀, hLabel, hInf⟩ := hWin a
    obtain ⟨_, hMove₀⟩ := (pebbleFrameGameStep_iff ℱ 3 _ N₀).mp (pebbleGame3_step_of_inf hInf)
    let N' := N₀.subnetwork ({x₀, y₀} : Set N₀.nodes)
    let x' : N'.nodes := ⟨x₀, Set.mem_insert x₀ {y₀}⟩
    let y' : N'.nodes := ⟨y₀, Set.mem_insert_of_mem x₀ (Set.mem_singleton y₀)⟩
    have hRMin' : ℱ.RMin (N'.label x' y') b c := by
      change ℱ.RMin (N₀.label x₀ y₀) b c
      rwa [hLabel]
    obtain ⟨M₁, f₁, z₁, hxz, hzy, hInf₁⟩ :=
      hMove₀ N' (N₀.subnetworkHom {x₀, y₀})
        (pair_subnetwork_withinPebbleBound_three N₀ x₀ y₀) x' y' b c hRMin'
    obtain ⟨hCons₁, _⟩ := (pebbleFrameGameStep_iff ℱ 3 _ M₁).mp (pebbleGame3_step_of_inf hInf₁)
    have hxy₁ : M₁.label (f₁ x') (f₁ y') = a := by
      rw [← f₁.map_label x' y']
      exact hLabel
    have hyz₁ : M₁.label (f₁ y') z₁ = ℱ.hat c := by
      rw [hCons₁.label_symm (f₁ y') z₁, hzy]
    have htri := hCons₁.tri_R (f₁ x') z₁ (f₁ y')
    rwa [hxz, hxy₁, hyz₁] at htri
  have hwk3r3 : ∀ a b c : F, ℱ.R a (ℱ.hat b) (ℱ.hat c) → ℱ.R b (ℱ.hat c) (ℱ.hat a) := by
    intro a b c hR
    obtain ⟨b', c', hb'b, hc'c, hRMin⟩ := hMin a (ℱ.hat b) (ℱ.hat c) hR
    obtain ⟨N₀, x₀, y₀, hLabel, hInf⟩ := hWin a
    obtain ⟨_, hMove₀⟩ := (pebbleFrameGameStep_iff ℱ 3 _ N₀).mp (pebbleGame3_step_of_inf hInf)
    let N' := N₀.subnetwork ({x₀, y₀} : Set N₀.nodes)
    let x' : N'.nodes := ⟨x₀, Set.mem_insert x₀ {y₀}⟩
    let y' : N'.nodes := ⟨y₀, Set.mem_insert_of_mem x₀ (Set.mem_singleton y₀)⟩
    have hRMin' : ℱ.RMin (N'.label x' y') b' c' := by
      change ℱ.RMin (N₀.label x₀ y₀) b' c'
      rwa [hLabel]
    obtain ⟨M₁, f₁, z₁, hxz, hzy, hInf₁⟩ :=
      hMove₀ N' (N₀.subnetworkHom {x₀, y₀})
        (pair_subnetwork_withinPebbleBound_three N₀ x₀ y₀) x' y' b' c' hRMin'
    obtain ⟨hCons₁, _⟩ := (pebbleFrameGameStep_iff ℱ 3 _ M₁).mp (pebbleGame3_step_of_inf hInf₁)
    have hzx₁ : M₁.label z₁ (f₁ x') = ℱ.hat b' := by
      rw [hCons₁.label_symm z₁ (f₁ x'), hxz]
    have hyx₁ : M₁.label (f₁ y') (f₁ x') = ℱ.hat a := by
      rw [hCons₁.label_symm (f₁ y') (f₁ x'), ← f₁.map_label x' y']
      change ℱ.hat (N₀.label x₀ y₀) = ℱ.hat a
      rw [hLabel]
    have htri := hCons₁.tri_R z₁ (f₁ x') (f₁ y')
    rw [hzx₁, hzy, hyx₁] at htri
    have hble : b ≤ ℱ.hat b' := by
      have h := (ℱ.hat_anti b' (ℱ.hat b)).mp hb'b
      rwa [ℱ.hat_hat b] at h
    exact ℱ.r_up_second b c' (ℱ.hat c) (ℱ.hat a) hc'c
      (ℱ.r_down_first b (ℱ.hat b') c' (ℱ.hat a) hble htri)
  have hwk3i1 : ∀ a b c : F, ℱ.RMin a b c →
      ∃ d : F, d = ℱ.hat d ∧ ℱ.I d ∧ ℱ.R d (ℱ.hat b) b ∧ ℱ.R d c (ℱ.hat c) := by
    intro a b c hRMin
    obtain ⟨N₀, x₀, y₀, hLabel, hInf⟩ := hWin a
    obtain ⟨_, hMove₀⟩ := (pebbleFrameGameStep_iff ℱ 3 _ N₀).mp (pebbleGame3_step_of_inf hInf)
    let N' := N₀.subnetwork ({x₀, y₀} : Set N₀.nodes)
    let x' : N'.nodes := ⟨x₀, Set.mem_insert x₀ {y₀}⟩
    let y' : N'.nodes := ⟨y₀, Set.mem_insert_of_mem x₀ (Set.mem_singleton y₀)⟩
    have hRMin' : ℱ.RMin (N'.label x' y') b c := by
      change ℱ.RMin (N₀.label x₀ y₀) b c
      rwa [hLabel]
    obtain ⟨M₁, f₁, z₁, hxz, hzy, hInf₁⟩ :=
      hMove₀ N' (N₀.subnetworkHom {x₀, y₀})
        (pair_subnetwork_withinPebbleBound_three N₀ x₀ y₀) x' y' b c hRMin'
    obtain ⟨hCons₁, _⟩ := (pebbleFrameGameStep_iff ℱ 3 _ M₁).mp (pebbleGame3_step_of_inf hInf₁)
    refine ⟨M₁.label z₁ z₁, hCons₁.label_symm z₁ z₁, hCons₁.diag_I z₁, ?_, ?_⟩
    · have htri := hCons₁.tri_R z₁ z₁ (f₁ x')
      rwa [hCons₁.label_symm z₁ (f₁ x'), hxz] at htri
    · have htri := hCons₁.tri_R z₁ z₁ (f₁ y')
      rwa [hCons₁.label_symm (f₁ y') z₁, hzy] at htri
  have hwk3i2 : ∀ a b c d : F, d = ℱ.hat d → ℱ.I d → ℱ.R a d a → ℱ.RMin a b c → ℱ.R b d b := by
    intro a b c d hhatD hId hRada hRMin
    have hRda : ℱ.R d a (ℱ.hat a) := by
      have h1 : ℱ.R a (ℱ.hat d) (ℱ.hat (ℱ.hat a)) := by
        rw [← hhatD, ℱ.hat_hat a]
        exact hRada
      have h2 := hwk3r3 a d (ℱ.hat a) h1
      rwa [ℱ.hat_hat a] at h2
    have hRMin_d := rMin_self_hat_of_r ℱ hPhi2F hMin hId hhatD hRda
    obtain ⟨N₀, x₀, y₀, hLabel, hInf⟩ := hWin d
    obtain ⟨hCons₀, hMove₀⟩ := (pebbleFrameGameStep_iff ℱ 3 _ N₀).mp (pebbleGame3_step_of_inf hInf)
    have hDiag₀ : N₀.label x₀ x₀ = d := diag_label_eq_of_consistent hCons₀ hId hhatD.symm hLabel
    let N₁ := N₀.subnetwork ({x₀} : Set N₀.nodes)
    let x₁ : N₁.nodes := ⟨x₀, Set.mem_singleton x₀⟩
    have hRMin₁ : ℱ.RMin (N₁.label x₁ x₁) a (ℱ.hat a) := by
      change ℱ.RMin (N₀.label x₀ x₀) a (ℱ.hat a)
      rwa [hDiag₀]
    obtain ⟨M₁, f₁, z₁, hx₁z₁, _, hInf₁⟩ :=
      hMove₀ N₁ (N₀.subnetworkHom {x₀})
        (singleton_subnetwork_withinPebbleBound_three N₀ x₀) x₁ x₁ a (ℱ.hat a) hRMin₁
    obtain ⟨_, hMove₁⟩ := (pebbleFrameGameStep_iff ℱ 3 _ M₁).mp (pebbleGame3_step_of_inf hInf₁)
    have hu₁u₁ : M₁.label (f₁ x₁) (f₁ x₁) = d := by
      rw [← f₁.map_label x₁ x₁]
      exact hDiag₀
    let N₂ := M₁.subnetwork ({f₁ x₁, z₁} : Set M₁.nodes)
    let u₂ : N₂.nodes := ⟨f₁ x₁, Set.mem_insert (f₁ x₁) {z₁}⟩
    let v₂ : N₂.nodes := ⟨z₁, Set.mem_insert_of_mem (f₁ x₁) (Set.mem_singleton z₁)⟩
    have hRMin₂ : ℱ.RMin (N₂.label u₂ v₂) b c := by
      change ℱ.RMin (M₁.label (f₁ x₁) z₁) b c
      rwa [hx₁z₁]
    obtain ⟨M₂, f₂, z₂, hu₂z₂, _, hInf₂⟩ :=
      hMove₁ N₂ (M₁.subnetworkHom {f₁ x₁, z₁})
        (pair_subnetwork_withinPebbleBound_three M₁ (f₁ x₁) z₁) u₂ v₂ b c hRMin₂
    obtain ⟨hCons₂, _⟩ := (pebbleFrameGameStep_iff ℱ 3 _ M₂).mp (pebbleGame3_step_of_inf hInf₂)
    have hu₂u₂ : M₂.label (f₂ u₂) (f₂ u₂) = d := by
      rw [← f₂.map_label u₂ u₂]
      exact hu₁u₁
    have htri := hCons₂.tri_R (f₂ u₂) (f₂ u₂) z₂
    rw [hu₂u₂, hCons₂.label_symm z₂ (f₂ u₂), hu₂z₂] at htri
    exact hw2r1 d b hId hhatD.symm htri
  have hwk3i3 : ∀ a b c d : F, d = ℱ.hat d → ℱ.I d → ℱ.R a a d → ℱ.RMin a b c → ℱ.R c c d := by
    intro a b c d hhatD hId hRaad hRMin
    have hRda : ℱ.R d (ℱ.hat a) a := by
      have h1 : ℱ.R a (ℱ.hat (ℱ.hat a)) (ℱ.hat d) := by
        rw [← hhatD, ℱ.hat_hat a]
        exact hRaad
      have h2 := hwk3r3 a (ℱ.hat a) d h1
      have h3 := hwk3r3 (ℱ.hat a) d a h2
      rwa [ℱ.hat_hat a] at h3
    have hRMin_d : ℱ.RMin d (ℱ.hat a) a := by
      have hRda' : ℱ.R d (ℱ.hat a) (ℱ.hat (ℱ.hat a)) := by
        rwa [ℱ.hat_hat a]
      have h := rMin_self_hat_of_r ℱ hPhi2F hMin hId hhatD hRda'
      rwa [ℱ.hat_hat a] at h
    obtain ⟨N₀, x₀, y₀, hLabel, hInf⟩ := hWin d
    obtain ⟨hCons₀, hMove₀⟩ := (pebbleFrameGameStep_iff ℱ 3 _ N₀).mp (pebbleGame3_step_of_inf hInf)
    have hDiag₀ : N₀.label x₀ x₀ = d := diag_label_eq_of_consistent hCons₀ hId hhatD.symm hLabel
    let N₁ := N₀.subnetwork ({x₀} : Set N₀.nodes)
    let x₁ : N₁.nodes := ⟨x₀, Set.mem_singleton x₀⟩
    have hRMin₁ : ℱ.RMin (N₁.label x₁ x₁) (ℱ.hat a) a := by
      change ℱ.RMin (N₀.label x₀ x₀) (ℱ.hat a) a
      rwa [hDiag₀]
    obtain ⟨M₁, f₁, z₁, _, hz₁x₁, hInf₁⟩ :=
      hMove₀ N₁ (N₀.subnetworkHom {x₀})
        (singleton_subnetwork_withinPebbleBound_three N₀ x₀) x₁ x₁ (ℱ.hat a) a hRMin₁
    obtain ⟨_, hMove₁⟩ := (pebbleFrameGameStep_iff ℱ 3 _ M₁).mp (pebbleGame3_step_of_inf hInf₁)
    have hu₁u₁ : M₁.label (f₁ x₁) (f₁ x₁) = d := by
      rw [← f₁.map_label x₁ x₁]
      exact hDiag₀
    let N₂ := M₁.subnetwork ({z₁, f₁ x₁} : Set M₁.nodes)
    let z₂' : N₂.nodes := ⟨z₁, Set.mem_insert z₁ {f₁ x₁}⟩
    let u₂ : N₂.nodes := ⟨f₁ x₁, Set.mem_insert_of_mem z₁ (Set.mem_singleton (f₁ x₁))⟩
    have hRMin₂ : ℱ.RMin (N₂.label z₂' u₂) b c := by
      change ℱ.RMin (M₁.label z₁ (f₁ x₁)) b c
      rwa [hz₁x₁]
    obtain ⟨M₂, f₂, z₂, _, hz₂u₂, hInf₂⟩ :=
      hMove₁ N₂ (M₁.subnetworkHom {z₁, f₁ x₁})
        (pair_subnetwork_withinPebbleBound_three M₁ z₁ (f₁ x₁)) z₂' u₂ b c hRMin₂
    obtain ⟨hCons₂, _⟩ := (pebbleFrameGameStep_iff ℱ 3 _ M₂).mp (pebbleGame3_step_of_inf hInf₂)
    have hu₂u₂ : M₂.label (f₂ u₂) (f₂ u₂) = d := by
      rw [← f₂.map_label u₂ u₂]
      exact hu₁u₁
    have htri := hCons₂.tri_R (f₂ u₂) (f₂ u₂) z₂
    rw [hu₂u₂, hCons₂.label_symm (f₂ u₂) z₂, hz₂u₂] at htri
    have h := hw2r2 d (ℱ.hat c) hId hhatD.symm (by rwa [ℱ.hat_hat c])
    rwa [ℱ.hat_hat c] at h
  exact ⟨hPhi2F, hwk3r1, hwk3r3, hwk3i1, hwk3i2, hwk3i3⟩

/-- **Theorem 2** (soundness direction, `theo:wk2`, `main.tex:605-608`): every bounded cyclic
involutive unital $d\ell$-magma `A` in $\mathsf{wkRA}_3$ has a prime-filter frame satisfying
`SatisfiesPhi3Frame`. -/
theorem inWkRA_three_imp_satisfiesPhi3Frame (A : Type u)
    [CyclicInvolutiveUnitalDLatticeMagma A] [h : InWkRA 3 A] :
    SatisfiesPhi3Frame (primeFilterFrame A) :=
  satisfiesPhi3Frame_of_existsWins_three (primeFilterFrame A)
    (fun _ _ _ hR ↦ primeFilterFrame_exists_rMin hR) h.exists_wins

/-- Corollary of **Theorem 2** (soundness direction): every algebra in $\mathsf{wkRA}_3$
satisfies $\Phi_3^{\sharp}$. -/
theorem inWkRA_three_imp_satisfiesPhi3Sharp (A : Type u)
    [CyclicInvolutiveUnitalDLatticeMagma A] [InWkRA 3 A] :
    SatisfiesPhi3Sharp A :=
  (satisfiesPhi3Sharp_iff_satisfiesPhi3Frame A).mpr (inWkRA_three_imp_satisfiesPhi3Frame A)

/-- Corollary of **Theorem 2** (soundness direction): every algebra in $\mathsf{wkRA}_3$
satisfies the literal first-order theory $\Phi_3$. -/
theorem inWkRA_three_imp_satisfiesPhi3 (A : Type u)
    [CyclicInvolutiveUnitalDLatticeMagma A] [InWkRA 3 A] :
    SatisfiesPhi3 A :=
  satisfiesPhi3_of_satisfiesPhi3Frame A (inWkRA_three_imp_satisfiesPhi3Frame A)

end Theorem2Soundness

end Papers.arxiv_2301_02213
