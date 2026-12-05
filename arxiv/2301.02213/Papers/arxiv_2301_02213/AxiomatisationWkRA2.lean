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

public import Papers.arxiv_2301_02213.FrameGames

import Mathlib.Order.PrimeSeparator

/-!
# Finite Axiomatisation of $\mathsf{wkRA}_2$

First-order quasiequational axiomatisation $\Phi_2$ of the class $\mathsf{wkRA}_2$ of bounded
cyclic involutive unital $d\ell$-magmas for which $\exists$ has a winning strategy in the
$2$-pebble frame game $G^2(\mathcal{F}(\mathcal{A}))$, and its frame correspondence on the
prime-filter relevance frame $\mathcal{F}(\mathcal{A})$.

## Main declarations

- `SatisfiesPhi2`, `satisfiesPhi2_iff`: the five quasiequations defining $\Phi_2$ on a bounded
  cyclic involutive unital $d\ell$-magma.
- `SatisfiesPhi2Frame`, `satisfiesPhi2Frame_iff`: the four frame conditions corresponding to
  $\Phi_2$ on a relevance frame $\mathcal{F}$.
- `satisfiesPhi2_iff_satisfiesPhi2Frame`: equivalence $\mathcal{A} \models \Phi_2 \iff
  \mathcal{F}(\mathcal{A}) \models \mathrm{frame}(\Phi_2)$ for all bounded cyclic involutive
  unital $d\ell$-magmas $\mathcal{A}$.
- `existsWinsPebbleFrameGame_two_iff_satisfiesPhi2Frame`: equivalence between $\exists$ having a
  winning strategy in $G^2(\mathcal{F})$ and $\mathcal{F} \models \mathrm{frame}(\Phi_2)$.
- `inWkRA_two_iff_satisfiesPhi2`: Theorem 1, showing $\mathcal{A} \in \mathsf{wkRA}_2 \iff
  \mathcal{A} \models \Phi_2$.
- `weakeningRel_punit_nontrivial_satisfiesPhi2_inWkRA_two`: non-vacuity witness showing that
  `WeakeningRel PUnit` is nontrivial and satisfies both `SatisfiesPhi2` and `InWkRA 2`.

## Source correspondence

From `main.tex` (`arXiv:2301.02213v1`), Section 4
(`main.tex:508-554`):
- Definition (`main.tex:510-522`): `SatisfiesPhi2`, `satisfiesPhi2_iff`.
- Lemma 1 (`lem:phi2frame`, `main.tex:528-544`): `SatisfiesPhi2Frame`,
  `satisfiesPhi2_iff_satisfiesPhi2Frame`.
- Theorem 1 (`main.tex:546-554`): `existsWinsPebbleFrameGame_two_iff_satisfiesPhi2Frame`,
  `inWkRA_two_iff_satisfiesPhi2`.

## Standard axioms

All proofs in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

universe u

namespace Papers.arxiv_2301_02213

open CyclicInvolutiveUnitalDLatticeMagma

/-! ### Quasiequational Theory $\Phi_2$ and Frame Conditions -/

section Definitions

/-- First-order quasiequational theory $\Phi_2$ (`main.tex:510-522`) on a bounded cyclic
involutive unital $d\ell$-magma `A`. -/
def SatisfiesPhi2 (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] : Prop :=
  (∀ s : A, s ⊓ ~s ≤ zero) ∧
    (∀ s t : A, s ≤ t ↔ (s * ~t) ⊓ 1 ≤ zero) ∧
    (∀ s t u : A, s ≤ t * u → s * t ≤ ~u → s ⊓ 1 ≤ zero) ∧
    (∀ s t u : A, s ≤ t * u → u * s ≤ ~t → s ⊓ 1 ≤ zero) ∧
    (∀ s t u v : A, s ≤ t * u →
      (s ⊓ 1 ⊓ (t * v)) ⊔ (1 ⊓ s ⊓ (~v * u)) ≤ zero → s ⊓ 1 ≤ zero)

/-- Definitional equivalence unfolding `SatisfiesPhi2` into its five quasiequations. -/
theorem satisfiesPhi2_iff (A : Type u) [CyclicInvolutiveUnitalDLatticeMagma A] :
    SatisfiesPhi2 A ↔
      (∀ s : A, s ⊓ ~s ≤ zero) ∧
        (∀ s t : A, s ≤ t ↔ (s * ~t) ⊓ 1 ≤ zero) ∧
        (∀ s t u : A, s ≤ t * u → s * t ≤ ~u → s ⊓ 1 ≤ zero) ∧
        (∀ s t u : A, s ≤ t * u → u * s ≤ ~t → s ⊓ 1 ≤ zero) ∧
        (∀ s t u v : A, s ≤ t * u →
          (s ⊓ 1 ⊓ (t * v)) ⊔ (1 ⊓ s ⊓ (~v * u)) ≤ zero → s ⊓ 1 ≤ zero) :=
  Iff.rfl

/-- First quasiequation of $\Phi_2$: $s \cdot {\sim}s \le 0$. -/
theorem SatisfiesPhi2.inf_tilde_le_zero {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (h : SatisfiesPhi2 A) (s : A) : s ⊓ ~s ≤ zero :=
  h.1 s

/-- Second quasiequation of $\Phi_2$: $s \le t \iff (s ; {\sim}t) \cdot 1 \le 0$. -/
theorem SatisfiesPhi2.le_iff {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (h : SatisfiesPhi2 A) (s t : A) : s ≤ t ↔ (s * ~t) ⊓ 1 ≤ zero :=
  h.2.1 s t

/-- Third quasiequation of $\Phi_2$:
$s \le t ; u \wedge s ; t \le {\sim}u \implies s \cdot 1 \le 0$. -/
theorem SatisfiesPhi2.quasi3 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (h : SatisfiesPhi2 A) {s t u : A} (h1 : s ≤ t * u) (h2 : s * t ≤ ~u) : s ⊓ 1 ≤ zero :=
  h.2.2.1 s t u h1 h2

/-- Fourth quasiequation of $\Phi_2$:
$s \le t ; u \wedge u ; s \le {\sim}t \implies s \cdot 1 \le 0$. -/
theorem SatisfiesPhi2.quasi4 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (h : SatisfiesPhi2 A) {s t u : A} (h1 : s ≤ t * u) (h2 : u * s ≤ ~t) : s ⊓ 1 ≤ zero :=
  h.2.2.2.1 s t u h1 h2

/-- Fifth quasiequation of $\Phi_2$:
$s \le t ; u \wedge (s \cdot 1 \cdot t ; v) + (1 \cdot s \cdot {\sim}v ; u) \le 0 \implies
s \cdot 1 \le 0$. -/
theorem SatisfiesPhi2.quasi5 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (h : SatisfiesPhi2 A) {s t u v : A} (h1 : s ≤ t * u)
    (h2 : (s ⊓ 1 ⊓ (t * v)) ⊔ (1 ⊓ s ⊓ (~v * u)) ≤ zero) : s ⊓ 1 ≤ zero :=
  h.2.2.2.2 s t u v h1 h2

/-- Frame conditions (`main.tex:533-537`) corresponding to $\Phi_2$ on a relevance frame
$\mathcal{F}$. -/
def SatisfiesPhi2Frame {F : Type u} (ℱ : RelevanceFrame F) : Prop :=
  (∀ a : F, ∃ b : F, ℱ.I b ∧ ℱ.hat b = b ∧ ℱ.R b a (ℱ.hat a)) ∧
    (∀ a b : F, ℱ.I a → ℱ.hat a = a → ℱ.R a b (ℱ.hat b) → ℱ.R b a b) ∧
    (∀ a b : F, ℱ.I a → ℱ.hat a = a → ℱ.R a b (ℱ.hat b) → ℱ.R (ℱ.hat b) (ℱ.hat b) a) ∧
    (∀ a b c : F, ℱ.I a → ℱ.hat a = a → ℱ.RMin a b c → b = ℱ.hat c)

/-- Definitional equivalence unfolding `SatisfiesPhi2Frame` into its four frame conditions. -/
theorem satisfiesPhi2Frame_iff {F : Type u} (ℱ : RelevanceFrame F) :
    SatisfiesPhi2Frame ℱ ↔
      (∀ a : F, ∃ b : F, ℱ.I b ∧ ℱ.hat b = b ∧ ℱ.R b a (ℱ.hat a)) ∧
        (∀ a b : F, ℱ.I a → ℱ.hat a = a → ℱ.R a b (ℱ.hat b) → ℱ.R b a b) ∧
        (∀ a b : F, ℱ.I a → ℱ.hat a = a → ℱ.R a b (ℱ.hat b) → ℱ.R (ℱ.hat b) (ℱ.hat b) a) ∧
        (∀ a b c : F, ℱ.I a → ℱ.hat a = a → ℱ.RMin a b c → b = ℱ.hat c) :=
  Iff.rfl

end Definitions

/-! ### Prime Filter Separation Helpers -/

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

private theorem primeFilter_one_mem_hat_of_zero_notMem {A : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma A] {U : PrimeFilterCarrier A}
    (h0 : (zero : A) ∉ U) : (1 : A) ∈ (primeFilterFrame A).hat U :=
  (PrimeFilterCarrier.mem_hat U 1).mpr (by simpa [zero_def] using h0)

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

end PrimeFilterHelpers

/-! ### Lemma 1: Frame Correspondence for $\Phi_2$ -/

section Lemma1

private theorem phi2Frame_w2id {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hPhi2 : SatisfiesPhi2 A) (U : PrimeFilterCarrier A) :
    ∃ B : PrimeFilterCarrier A,
      (primeFilterFrame A).I B ∧ (primeFilterFrame A).hat B = B ∧
        (primeFilterFrame A).R B U ((primeFilterFrame A).hat U) := by
  let F₀ : Order.PFilter A := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def
      (F := {z : A | ∃ x ∈ U, ∃ y ∈ (primeFilterFrame A).hat U, (x * y) ⊓ 1 ≤ z})
      ⟨1, ⊤, U.top_mem, ⊤, ((primeFilterFrame A).hat U).top_mem, inf_le_right⟩
      (fun z₁ ⟨x₁, hx₁, y₁, hy₁, hz₁⟩ z₂ ⟨x₂, hx₂, y₂, hy₂, hz₂⟩ ↦ by
        refine ⟨z₁ ⊓ z₂, ⟨x₁ ⊓ x₂, U.inf_mem hx₁ hx₂,
          y₁ ⊓ y₂, ((primeFilterFrame A).hat U).inf_mem hy₁ hy₂, ?_⟩,
          inf_le_left, inf_le_right⟩
        exact le_inf
          ((inf_le_inf_right 1 (mul_le_mul inf_le_left inf_le_left)).trans hz₁)
          ((inf_le_inf_right 1 (mul_le_mul inf_le_right inf_le_right)).trans hz₂))
      (fun hzz' ⟨x, hx, y, hy, hz⟩ ↦ ⟨x, hx, y, hy, hz.trans hzz'⟩)
  have hdisj : Disjoint (F₀ : Set A) (Order.Ideal.principal (zero : A) : Set A) := by
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, y, hy, hz⟩ hz0
    rw [SetLike.mem_coe, Order.Ideal.mem_principal] at hz0
    have hle0 : (x * ~(~y)) ⊓ 1 ≤ zero := by
      rw [tilde_tilde]
      exact hz.trans hz0
    have hxy : x ≤ ~y := (hPhi2.le_iff x (~y)).mpr hle0
    rw [mem_primeFilterFrame_hat] at hy
    exact hy (U.mem_of_le hxy hx)
  obtain ⟨B, hFB, hBI⟩ :=
    exists_primeFilter_of_disjoint F₀ (Order.Ideal.principal (zero : A)) hdisj
  have h1B : (1 : A) ∈ B :=
    hFB ⟨⊤, U.top_mem, ⊤, ((primeFilterFrame A).hat U).top_mem, inf_le_right⟩
  have h0B : (zero : A) ∉ B :=
    Set.disjoint_right.mp hBI Order.Ideal.mem_principal_self
  refine ⟨B, h1B, primeFilter_hat_eq_self hPhi2 h1B h0B, fun x hx y hy ↦ ?_⟩
  have hxy1 : (x * y) ⊓ 1 ∈ B := hFB ⟨x, hx, y, hy, le_rfl⟩
  exact B.mem_of_le inf_le_left hxy1

private theorem phi2Frame_w2r1 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hPhi2 : SatisfiesPhi2 A) (U V : PrimeFilterCarrier A)
    (hIU : (primeFilterFrame A).I U) (hhatU : (primeFilterFrame A).hat U = U)
    (hR : (primeFilterFrame A).R U V ((primeFilterFrame A).hat V)) :
    (primeFilterFrame A).R V U V := by
  have h0U : (zero : A) ∉ U := primeFilter_zero_notMem_of_hat_eq hIU hhatU
  intro x hx y hy
  by_contra hxyV
  have hnxy : ~(x * y) ∈ (primeFilterFrame A).hat V := by
    rw [mem_primeFilterFrame_hat, tilde_tilde]
    exact hxyV
  have hy_nxy : y * ~(x * y) ∈ U := hR y hy (~(x * y)) hnxy
  let s : A := x ⊓ (y * ~(x * y))
  have hsU : s ∈ U := U.inf_mem hx hy_nxy
  have h1 : s ≤ y * ~(x * y) := inf_le_right
  have h2 : s * y ≤ ~(~(x * y)) := by
    rw [tilde_tilde]
    exact mul_le_mul_right inf_le_left y
  have hs1 : s ⊓ 1 ≤ zero := hPhi2.quasi3 h1 h2
  exact h0U (U.mem_of_le hs1 (U.inf_mem hsU hIU))

private theorem phi2Frame_w2r2 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hPhi2 : SatisfiesPhi2 A) (U V : PrimeFilterCarrier A)
    (hIU : (primeFilterFrame A).I U) (hhatU : (primeFilterFrame A).hat U = U)
    (hR : (primeFilterFrame A).R U V ((primeFilterFrame A).hat V)) :
    (primeFilterFrame A).R ((primeFilterFrame A).hat V) ((primeFilterFrame A).hat V) U := by
  have h0U : (zero : A) ∉ U := primeFilter_zero_notMem_of_hat_eq hIU hhatU
  intro x hx y hy
  by_contra hxyVhat
  rw [mem_primeFilterFrame_hat] at hxyVhat
  have hnxy : ~(x * y) ∈ V := by
    by_contra hmem
    exact hxyVhat hmem
  have hnxy_x : ~(x * y) * x ∈ U := hR (~(x * y)) hnxy x hx
  let s : A := y ⊓ (~(x * y) * x)
  have hsU : s ∈ U := U.inf_mem hy hnxy_x
  have h1 : s ≤ ~(x * y) * x := inf_le_right
  have h2 : x * s ≤ ~(~(x * y)) := by
    rw [tilde_tilde]
    exact mul_le_mul_left x inf_le_left
  have hs1 : s ⊓ 1 ≤ zero := hPhi2.quasi4 h1 h2
  exact h0U (U.mem_of_le hs1 (U.inf_mem hsU hIU))

private theorem phi2Frame_w2r3 {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hPhi2 : SatisfiesPhi2 A) (U V W : PrimeFilterCarrier A)
    (hIU : (primeFilterFrame A).I U) (hhatU : (primeFilterFrame A).hat U = U)
    (hRMin : (primeFilterFrame A).RMin U V W) :
    V = (primeFilterFrame A).hat W := by
  have h0U : (zero : A) ∉ U := primeFilter_zero_notMem_of_hat_eq hIU hhatU
  have hWhatLeV : (primeFilterFrame A).hat W ≤ V := by
    intro v hvV
    rw [SetLike.mem_coe, mem_primeFilterFrame_hat]
    intro hnvW
    have hvnvU : v * ~v ∈ U := hRMin.r v hvV (~v) hnvW
    have hle0 : (v * ~v) ⊓ 1 ≤ zero := (hPhi2.le_iff v v).mp le_rfl
    exact h0U (U.mem_of_le hle0 (U.inf_mem hvnvU hIU))
  have hRWhatW : (primeFilterFrame A).R U ((primeFilterFrame A).hat W) W := by
    by_contra hnotR
    change ¬(∀ x ∈ (primeFilterFrame A).hat W, ∀ u ∈ W, x * u ∈ U) at hnotR
    push Not at hnotR
    obtain ⟨x₀, hx₀, u₀, hu₀, hx₀u₀⟩ := hnotR
    let v : A := ~x₀
    have hvNotW : v ∉ W := by
      rw [mem_primeFilterFrame_hat] at hx₀
      exact hx₀
    let F_W : Order.PFilter A := Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def
        (F := {z : A | ∃ w ∈ W, w ⊓ v ≤ z})
        ⟨⊤, ⊤, W.top_mem, le_top⟩
        (fun z₁ ⟨w₁, hw₁, hz₁⟩ z₂ ⟨w₂, hw₂, hz₂⟩ ↦
          ⟨z₁ ⊓ z₂, ⟨w₁ ⊓ w₂, W.inf_mem hw₁ hw₂,
            le_inf ((inf_le_inf_right v inf_le_left).trans hz₁)
              ((inf_le_inf_right v inf_le_right).trans hz₂)⟩,
            inf_le_left, inf_le_right⟩)
        (fun hzz' ⟨w, hw, hz⟩ ↦ ⟨w, hw, hz.trans hzz'⟩)
    let I_W : Order.Ideal A :=
      { carrier := {z : A | ∃ t ∈ V, t * z ∉ U}
        lower' := fun _ _ hz'z ⟨t, ht, htz⟩ ↦
          ⟨t, ht, fun htz' ↦ htz (U.mem_of_le (mul_le_mul_left t hz'z) htz')⟩
        nonempty' := ⟨⊥, ⊤, V.top_mem, by rw [mul_bot]; exact U.bot_notMem⟩
        directed' := fun z₁ ⟨t₁, ht₁, ht₁z₁⟩ z₂ ⟨t₂, ht₂, ht₂z₂⟩ ↦ by
          refine ⟨z₁ ⊔ z₂, ⟨t₁ ⊓ t₂, V.inf_mem ht₁ ht₂, ?_⟩, le_sup_left, le_sup_right⟩
          rw [CyclicInvolutiveUnitalDLatticeMagma.mul_sup, U.sup_mem_iff]
          push Not
          exact ⟨fun h ↦ ht₁z₁ (U.mem_of_le (mul_le_mul_right inf_le_left z₁) h),
            fun h ↦ ht₂z₂ (U.mem_of_le (mul_le_mul_right inf_le_right z₂) h)⟩ }
    have hnotDisj : ¬Disjoint (F_W : Set A) (I_W : Set A) := by
      intro hdisj
      obtain ⟨W', hFW', hW'I⟩ := exists_primeFilter_of_disjoint F_W I_W hdisj
      have hW'leW : W' ≤ W := fun w hw ↦
        hFW' ⟨w, hw, inf_le_left⟩
      have hRU : (primeFilterFrame A).R U V W' := by
        intro t ht w' hw'
        by_contra htw'
        exact Set.disjoint_left.mp hW'I hw' ⟨t, ht, htw'⟩
      have hEq : W' = W := (hRMin.minimal hRU le_rfl hW'leW).2
      have hvW' : v ∈ W' := hFW' ⟨⊤, W.top_mem, inf_le_right⟩
      exact hvNotW (hEq ▸ hvW')
    rw [Set.not_disjoint_iff] at hnotDisj
    obtain ⟨z, ⟨w₀, hw₀, hw₀v⟩, ⟨t₀, ht₀, ht₀z⟩⟩ := hnotDisj
    let v' : A := w₀ ⊓ v
    let u' : A := u₀ ⊓ w₀
    have hu'W : u' ∈ W := W.inf_mem hu₀ hw₀
    have ht₀v' : t₀ * v' ∉ U := fun h ↦
      ht₀z (U.mem_of_le (mul_le_mul_left t₀ hw₀v) h)
    have hnv'_eq : ~v' = ~w₀ ⊔ x₀ := by
      change ~(w₀ ⊓ ~x₀) = ~w₀ ⊔ x₀
      rw [tilde_inf, tilde_tilde]
    have hnw₀_w₀ : (~w₀ * w₀) ⊓ 1 ≤ zero := by
      have h := (hPhi2.le_iff (~w₀) (~w₀)).mp le_rfl
      rwa [tilde_tilde] at h
    have hnw₀_u' : ~w₀ * u' ∉ U := by
      intro hmem
      have hw₀_mem : ~w₀ * w₀ ∈ U := U.mem_of_le (mul_le_mul_left (~w₀) inf_le_right) hmem
      exact h0U (U.mem_of_le hnw₀_w₀ (U.inf_mem hw₀_mem hIU))
    have hx₀_u' : x₀ * u' ∉ U := fun hmem ↦
      hx₀u₀ (U.mem_of_le (mul_le_mul_left x₀ inf_le_left) hmem)
    have hnv'_u' : ~v' * u' ∉ U := by
      rw [hnv'_eq, CyclicInvolutiveUnitalDLatticeMagma.sup_mul, U.sup_mem_iff]
      push Not
      exact ⟨hnw₀_u', hx₀_u'⟩
    have hdisjNotU : (t₀ * v') ⊔ (~v' * u') ∉ U := by
      rw [U.sup_mem_iff]
      push Not
      exact ⟨ht₀v', hnv'_u'⟩
    have hnegInU : ~((t₀ * v') ⊔ (~v' * u')) ∈ U := by
      rw [mem_primeFilterFrame_hat_iff hhatU, tilde_tilde]
      exact hdisjNotU
    let d : A := (t₀ * v') ⊔ (~v' * u')
    let s : A := (t₀ * u') ⊓ 1 ⊓ ~d
    have hsU : s ∈ U := U.inf_mem (U.inf_mem (hRMin.r t₀ ht₀ u' hu'W) hIU) hnegInU
    have hs_le : s ≤ t₀ * u' := inf_le_left.trans inf_le_left
    have hs_le_nd : s ≤ ~d := inf_le_right
    have hq5 : (s ⊓ 1 ⊓ (t₀ * v')) ⊔ (1 ⊓ s ⊓ (~v' * u')) ≤ zero := by
      refine sup_le ?_ ?_
      · have ha : s ⊓ 1 ⊓ (t₀ * v') ≤ d := inf_le_right.trans le_sup_left
        have hb : s ⊓ 1 ⊓ (t₀ * v') ≤ ~d := (inf_le_left.trans inf_le_left).trans hs_le_nd
        exact (le_inf ha hb).trans (hPhi2.inf_tilde_le_zero d)
      · have ha : 1 ⊓ s ⊓ (~v' * u') ≤ d := inf_le_right.trans le_sup_right
        have hb : 1 ⊓ s ⊓ (~v' * u') ≤ ~d := (inf_le_left.trans inf_le_right).trans hs_le_nd
        exact (le_inf ha hb).trans (hPhi2.inf_tilde_le_zero d)
    exact h0U (U.mem_of_le (hPhi2.quasi5 hs_le hq5) (U.inf_mem hsU hIU))
  exact (hRMin.minimal hRWhatW hWhatLeV le_rfl).1.symm

private theorem satisfiesPhi2Frame_of_satisfiesPhi2 {A : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma A] (hPhi2 : SatisfiesPhi2 A) :
    SatisfiesPhi2Frame (primeFilterFrame A) :=
  ⟨phi2Frame_w2id hPhi2, phi2Frame_w2r1 hPhi2, phi2Frame_w2r2 hPhi2, phi2Frame_w2r3 hPhi2⟩

private theorem phi2_q1_of_frame {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hFrame : SatisfiesPhi2Frame (primeFilterFrame A)) (s : A) : s ⊓ ~s ≤ zero := by
  by_contra hnle
  obtain ⟨U, hsU, h0U⟩ := exists_primeFilter_mem_notMem hnle
  obtain ⟨B, h1B, hhatB, hR⟩ := hFrame.1 U
  have h1Uhat : (1 : A) ∈ (primeFilterFrame A).hat U :=
    primeFilter_one_mem_hat_of_zero_notMem h0U
  have hsB : s ∈ B := by
    have h := hR s (U.mem_of_le inf_le_left hsU) 1 h1Uhat
    rwa [CyclicInvolutiveUnitalDLatticeMagma.mul_one] at h
  have hnsB : ~s ∈ B := by
    have h := hR (~s) (U.mem_of_le inf_le_right hsU) 1 h1Uhat
    rwa [CyclicInvolutiveUnitalDLatticeMagma.mul_one] at h
  exact (mem_primeFilterFrame_hat_iff hhatB s).mp hsB hnsB

private theorem phi2_q2_of_frame {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hFrame : SatisfiesPhi2Frame (primeFilterFrame A)) (s t : A) :
    s ≤ t ↔ (s * ~t) ⊓ 1 ≤ zero := by
  refine ⟨fun hst ↦ ?_, fun hle0 ↦ ?_⟩
  · by_contra hnle
    obtain ⟨U, hU, h0U⟩ := exists_primeFilter_mem_notMem hnle
    obtain ⟨B, h1B, hhatB, hR⟩ := hFrame.1 U
    have h1Uhat : (1 : A) ∈ (primeFilterFrame A).hat U :=
      primeFilter_one_mem_hat_of_zero_notMem h0U
    have hstB : s * ~t ∈ B := by
      have h := hR (s * ~t) (U.mem_of_le inf_le_left hU) 1 h1Uhat
      rwa [CyclicInvolutiveUnitalDLatticeMagma.mul_one] at h
    obtain ⟨V, W, hsV, hntW, hRVW⟩ := exists_primeFilter_mul_split hstB
    obtain ⟨V', W', hV'V, hW'W, hRMin⟩ := primeFilterFrame_exists_rMin hRVW
    have hVeq : V' = (primeFilterFrame A).hat W' := hFrame.2.2.2 B V' W' h1B hhatB hRMin
    have hns : ~s ∉ W' := (mem_primeFilterFrame_hat_iff hVeq.symm s).mp (hV'V hsV)
    exact hns (W'.mem_of_le (tilde_anti hst) (hW'W hntW))
  · by_contra hnst
    obtain ⟨U, hsU, htU⟩ := exists_primeFilter_mem_notMem hnst
    have hntUhat : ~t ∈ (primeFilterFrame A).hat U := by
      rw [mem_primeFilterFrame_hat, tilde_tilde]
      exact htU
    obtain ⟨B, h1B, hhatB, hR⟩ := hFrame.1 U
    have h0B : (zero : A) ∉ B := primeFilter_zero_notMem_of_hat_eq h1B hhatB
    have hstB : s * ~t ∈ B := hR s hsU (~t) hntUhat
    exact h0B (B.mem_of_le hle0 (B.inf_mem hstB h1B))

private lemma phi2_exists_split_filters {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hFrame : SatisfiesPhi2Frame (primeFilterFrame A)) {s t u : A}
    (h1 : s ≤ t * u) (hnle : ¬ s ⊓ 1 ≤ zero) :
    ∃ A₀ B' C',
      (1 : A) ∈ A₀ ∧ (primeFilterFrame A).hat A₀ = A₀ ∧
      s ∈ A₀ ∧ t ∈ B' ∧ u ∈ C' ∧
      (primeFilterFrame A).R A₀ B' C' ∧ (primeFilterFrame A).hat B' = C' := by
  obtain ⟨U, hs1U, h0U⟩ := exists_primeFilter_mem_notMem hnle
  obtain ⟨A₀, h1A₀, hhatA₀, hRA₀⟩ := hFrame.1 U
  have h1Uhat : (1 : A) ∈ (primeFilterFrame A).hat U :=
    primeFilter_one_mem_hat_of_zero_notMem h0U
  have hsA₀ : s ∈ A₀ := by
    have h := hRA₀ s (U.mem_of_le inf_le_left hs1U) 1 h1Uhat
    rwa [CyclicInvolutiveUnitalDLatticeMagma.mul_one] at h
  obtain ⟨B, C, htB, huC, hR⟩ := exists_primeFilter_mul_split (A₀.mem_of_le h1 hsA₀)
  obtain ⟨B', C', hB'B, hC'C, hRMin⟩ := primeFilterFrame_exists_rMin hR
  have hBeq : B' = (primeFilterFrame A).hat C' := hFrame.2.2.2 A₀ B' C' h1A₀ hhatA₀ hRMin
  have hCeq : (primeFilterFrame A).hat B' = C' := by
    rw [hBeq]
    exact (primeFilterFrame A).hat_hat C'
  exact ⟨A₀, B', C', h1A₀, hhatA₀, hsA₀, hB'B htB, hC'C huC, hRMin.r, hCeq⟩

private theorem phi2_q3_of_frame {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hFrame : SatisfiesPhi2Frame (primeFilterFrame A)) {s t u : A}
    (h1 : s ≤ t * u) (h2 : s * t ≤ ~u) : s ⊓ 1 ≤ zero := by
  by_contra hnle
  obtain ⟨A₀, B', C', h1A₀, hhatA₀, hsA₀, htB', huC', hRA₀B'C', hCeq⟩ :=
    phi2_exists_split_filters hFrame h1 hnle
  have hRB'hat : (primeFilterFrame A).R A₀ B' ((primeFilterFrame A).hat B') := by
    rw [hCeq]
    exact hRA₀B'C'
  have hRB'A₀B' : (primeFilterFrame A).R B' A₀ B' := hFrame.2.1 A₀ B' h1A₀ hhatA₀ hRB'hat
  have hstB' : s * t ∈ B' := hRB'A₀B' s hsA₀ t htB'
  have hnuB' : ~u ∈ B' := B'.mem_of_le h2 hstB'
  exact (mem_primeFilterFrame_hat_iff hCeq u).mp huC' hnuB'

private theorem phi2_q4_of_frame {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hFrame : SatisfiesPhi2Frame (primeFilterFrame A)) {s t u : A}
    (h1 : s ≤ t * u) (h2 : u * s ≤ ~t) : s ⊓ 1 ≤ zero := by
  by_contra hnle
  obtain ⟨A₀, B', C', h1A₀, hhatA₀, hsA₀, htB', huC', hRA₀B'C', hCeq⟩ :=
    phi2_exists_split_filters hFrame h1 hnle
  have hRB'hat : (primeFilterFrame A).R A₀ B' ((primeFilterFrame A).hat B') := by
    rw [hCeq]
    exact hRA₀B'C'
  have hRC'C'A₀ : (primeFilterFrame A).R C' C' A₀ := by
    rw [← hCeq]
    exact hFrame.2.2.1 A₀ B' h1A₀ hhatA₀ hRB'hat
  have husC' : u * s ∈ C' := hRC'C'A₀ u huC' s hsA₀
  have hntC' : ~t ∈ C' := C'.mem_of_le h2 husC'
  have hntt : ~(~t) ∉ B' := (mem_primeFilterFrame_hat_iff hCeq (~t)).mp hntC'
  rw [tilde_tilde] at hntt
  exact hntt htB'

private theorem phi2_q5_of_frame {A : Type u} [CyclicInvolutiveUnitalDLatticeMagma A]
    (hFrame : SatisfiesPhi2Frame (primeFilterFrame A)) {s t u v : A}
    (h1 : s ≤ t * u) (h2 : (s ⊓ 1 ⊓ (t * v)) ⊔ (1 ⊓ s ⊓ (~v * u)) ≤ zero) : s ⊓ 1 ≤ zero := by
  by_contra hnle
  obtain ⟨A₀, B', C', h1A₀, hhatA₀, hsA₀, htB', huC', hRA₀B'C', hCeq⟩ :=
    phi2_exists_split_filters hFrame h1 hnle
  have h0A₀ : (zero : A) ∉ A₀ := primeFilter_zero_notMem_of_hat_eq h1A₀ hhatA₀
  by_cases hv : v ∈ C'
  · have htvA₀ : t * v ∈ A₀ := hRA₀B'C' t htB' v hv
    have hmem : s ⊓ 1 ⊓ (t * v) ∈ A₀ := A₀.inf_mem (A₀.inf_mem hsA₀ h1A₀) htvA₀
    exact h0A₀ (A₀.mem_of_le (le_sup_left.trans h2) hmem)
  · have hnvB' : ~v ∈ B' := by
      have hnv : ~v ∉ B' → False := fun hmem ↦ hv ((mem_primeFilterFrame_hat_iff hCeq v).mpr hmem)
      by_contra hmem
      exact hnv hmem
    have hnvuA₀ : ~v * u ∈ A₀ := hRA₀B'C' (~v) hnvB' u huC'
    have hmem : 1 ⊓ s ⊓ (~v * u) ∈ A₀ := A₀.inf_mem (A₀.inf_mem h1A₀ hsA₀) hnvuA₀
    exact h0A₀ (A₀.mem_of_le (le_sup_right.trans h2) hmem)

private theorem satisfiesPhi2_of_satisfiesPhi2Frame {A : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma A]
    (hFrame : SatisfiesPhi2Frame (primeFilterFrame A)) : SatisfiesPhi2 A :=
  ⟨phi2_q1_of_frame hFrame, phi2_q2_of_frame hFrame,
    fun _ _ _ h1 h2 ↦ phi2_q3_of_frame hFrame h1 h2,
    fun _ _ _ h1 h2 ↦ phi2_q4_of_frame hFrame h1 h2,
    fun _ _ _ _ h1 h2 ↦ phi2_q5_of_frame hFrame h1 h2⟩

/-- Lemma 1 (`lem:phi2frame`, `main.tex:528-544`): a bounded cyclic involutive unital
$d\ell$-magma `A` satisfies $\Phi_2$ if and only if `primeFilterFrame A` satisfies the four
frame conditions of `SatisfiesPhi2Frame`. -/
theorem satisfiesPhi2_iff_satisfiesPhi2Frame (A : Type u)
    [CyclicInvolutiveUnitalDLatticeMagma A] :
    SatisfiesPhi2 A ↔ SatisfiesPhi2Frame (primeFilterFrame A) :=
  ⟨satisfiesPhi2Frame_of_satisfiesPhi2, satisfiesPhi2_of_satisfiesPhi2Frame⟩

end Lemma1

/-! ### Theorem 1: Soundness and Completeness for $G^2(\mathcal{F})$ and $\mathsf{wkRA}_2$ -/

section Theorem1

private theorem singleton_subnetwork_withinPebbleBound_two {F : Type u} {ℱ : RelevanceFrame F}
    (N : FrameNetwork ℱ) (x₀ : N.nodes) :
    WithinPebbleBound 2 (N.subnetwork ({x₀} : Set N.nodes)) := by
  rw [show (2 : WithTop ℕ) = ((2 : ℕ) : WithTop ℕ) from rfl, withinPebbleBound_coe_iff]
  let _ : Unique (N.subnetwork ({x₀} : Set N.nodes)).nodes :=
    ⟨⟨⟨x₀, Set.mem_singleton x₀⟩⟩, fun ⟨y, hy⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hy)⟩
  refine ⟨inferInstance, ?_⟩
  rw [Fintype.card_unique]
  exact Nat.one_lt_two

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

private theorem satisfiesPhi2Frame_of_existsWins_two {F : Type u} (ℱ : RelevanceFrame F)
    (hMin : let _ : PartialOrder F := ℱ.toPartialOrder
      ∀ a b c : F, ℱ.R a b c → ∃ b' c' : F, b' ≤ b ∧ c' ≤ c ∧ ℱ.RMin a b' c')
    (hWin : ExistsWinsPebbleFrameGame ℱ 2 ⊤) :
    SatisfiesPhi2Frame ℱ := by
  let _ : PartialOrder F := ℱ.toPartialOrder
  rw [existsWinsPebbleFrameGame_omega_iff] at hWin
  have hStepOf : ∀ {N : FrameNetwork ℱ},
      ExistsWinsPebbleFrameGameInf ℱ 2 N →
      PebbleFrameGameStep ℱ 2 (ExistsWinsPebbleFrameGameInf ℱ 2) N := by
    intro N hInf
    rw [existsWinsPebbleFrameGameInf_iff] at hInf
    obtain ⟨P, hPN, hP⟩ := hInf
    have hStep := hP N hPN
    rw [pebbleFrameGameStep_iff] at hStep ⊢
    obtain ⟨hCons, hMove⟩ := hStep
    refine ⟨hCons, fun N' ι hB x y a b hRMin ↦ ?_⟩
    obtain ⟨M', f, z, hxz, hzy, hPM'⟩ := hMove N' ι hB x y a b hRMin
    exact ⟨M', f, z, hxz, hzy, (existsWinsPebbleFrameGameInf_iff ℱ 2 M').mpr ⟨P, hPM', hP⟩⟩
  have hCond4 : ∀ U V W : F,
      ℱ.I U → ℱ.hat U = U → ℱ.RMin U V W → V = ℱ.hat W := by
    intro U V W hIU hhatU hRMin
    obtain ⟨N₀, x₀, y₀, hLabel, hInf⟩ := hWin U
    have hStep₀ := hStepOf hInf
    rw [pebbleFrameGameStep_iff] at hStep₀
    obtain ⟨hCons₀, hMove₀⟩ := hStep₀
    have hDiag : N₀.label x₀ x₀ = U :=
      diag_label_eq_of_consistent hCons₀ hIU hhatU hLabel
    let N' := N₀.subnetwork ({x₀} : Set N₀.nodes)
    let x' : N'.nodes := ⟨x₀, Set.mem_singleton x₀⟩
    have hRMin' : ℱ.RMin (N'.label x' x') V W := by
      change ℱ.RMin (N₀.label x₀ x₀) V W
      rwa [hDiag]
    obtain ⟨M₁, f₁, z₁, hxz, hzy, hInf₁⟩ :=
      hMove₀ N' (N₀.subnetworkHom {x₀}) (singleton_subnetwork_withinPebbleBound_two N₀ x₀)
        x' x' V W hRMin'
    have hStep₁ := hStepOf hInf₁
    rw [pebbleFrameGameStep_iff] at hStep₁
    obtain ⟨hCons₁, _⟩ := hStep₁
    have hOpp := hCons₁.label_symm (f₁ x') z₁
    rw [hxz, hzy] at hOpp
    exact hOpp
  have hTwoStep : ∀ U V : F, ℱ.I U → ℱ.hat U = U → ℱ.R U V (ℱ.hat V) →
      ∃ (M₁ : FrameNetwork ℱ) (u z : M₁.nodes),
        M₁.IsConsistent ∧ M₁.label u u = U ∧ M₁.label u z = V ∧ M₁.label z u = ℱ.hat V := by
    intro U V hIU hhatU hR
    obtain ⟨V', W', hV'V, hW'W, hRMin⟩ := hMin U V (ℱ.hat V) hR
    have hV'eq : V' = ℱ.hat W' := hCond4 U V' W' hIU hhatU hRMin
    have hVleV' : V ≤ V' := by
      have hhat : ℱ.hat (ℱ.hat V) ≤ ℱ.hat W' :=
        (ℱ.hat_anti W' (ℱ.hat V)).mp hW'W
      rwa [ℱ.hat_hat V, ← hV'eq] at hhat
    have hVV' : V' = V := le_antisymm hV'V hVleV'
    have hWW' : W' = ℱ.hat V := by
      have h1 := congrArg ℱ.hat hV'eq
      rw [ℱ.hat_hat W', hVV'] at h1
      exact h1.symm
    have hRMin' : ℱ.RMin U V (ℱ.hat V) := by
      rwa [hVV', hWW'] at hRMin
    obtain ⟨N₀, x₀, y₀, hLabel, hInf⟩ := hWin U
    have hStep₀ := hStepOf hInf
    rw [pebbleFrameGameStep_iff] at hStep₀
    obtain ⟨hCons₀, hMove₀⟩ := hStep₀
    have hDiag : N₀.label x₀ x₀ = U :=
      diag_label_eq_of_consistent hCons₀ hIU hhatU hLabel
    let N' := N₀.subnetwork ({x₀} : Set N₀.nodes)
    let x' : N'.nodes := ⟨x₀, Set.mem_singleton x₀⟩
    have hRMin'' : ℱ.RMin (N'.label x' x') V (ℱ.hat V) := by
      change ℱ.RMin (N₀.label x₀ x₀) V (ℱ.hat V)
      rwa [hDiag]
    obtain ⟨M₁, f₁, z₁, hxz, hzy, hInf₁⟩ :=
      hMove₀ N' (N₀.subnetworkHom {x₀}) (singleton_subnetwork_withinPebbleBound_two N₀ x₀)
        x' x' V (ℱ.hat V) hRMin''
    have hStep₁ := hStepOf hInf₁
    rw [pebbleFrameGameStep_iff] at hStep₁
    obtain ⟨hCons₁, _⟩ := hStep₁
    have hxx : M₁.label (f₁ x') (f₁ x') = U := by
      rw [← f₁.map_label x' x']
      exact hDiag
    exact ⟨M₁, f₁ x', z₁, hCons₁, hxx, hxz, hzy⟩
  refine (satisfiesPhi2Frame_iff ℱ).mpr ⟨fun U ↦ ?_, fun U V hIU hhatU hR ↦ ?_,
    fun U V hIU hhatU hR ↦ ?_, hCond4⟩
  · obtain ⟨N₀, x₀, y₀, hLabel, hInf⟩ := hWin U
    have hStep₀ := hStepOf hInf
    rw [pebbleFrameGameStep_iff] at hStep₀
    obtain ⟨hCons₀, _⟩ := hStep₀
    refine ⟨N₀.label x₀ x₀, hCons₀.diag_I x₀, (hCons₀.label_symm x₀ x₀).symm, ?_⟩
    have htri := hCons₀.tri_R x₀ x₀ y₀
    rwa [hCons₀.label_symm y₀ x₀, hLabel] at htri
  · obtain ⟨M₁, u, z, hCons₁, huu, huz, _⟩ := hTwoStep U V hIU hhatU hR
    have htri := hCons₁.tri_R u z u
    rwa [huz, huu] at htri
  · obtain ⟨M₁, u, z, hCons₁, huu, _, hzu⟩ := hTwoStep U V hIU hhatU hR
    have htri := hCons₁.tri_R z u u
    rwa [hzu, huu] at htri

private def twoNodeLabel {F : Type u} (ℱ : RelevanceFrame F) (b₁ a b₂ : F) :
    ULift.{u} (Fin 2) → ULift.{u} (Fin 2) → F
  | ⟨0⟩, ⟨0⟩ => b₁
  | ⟨0⟩, ⟨1⟩ => a
  | ⟨1⟩, ⟨0⟩ => ℱ.hat a
  | ⟨1⟩, ⟨1⟩ => b₂

private def twoNodeNet {F : Type u} (ℱ : RelevanceFrame F) (b₁ a b₂ : F) : FrameNetwork ℱ where
  nodes := ULift.{u} (Fin 2)
  label := twoNodeLabel ℱ b₁ a b₂

private theorem twoNodeNet_isConsistent {F : Type u} (ℱ : RelevanceFrame F)
    (hFrame : SatisfiesPhi2Frame ℱ) {b₁ a b₂ : F}
    (hb₁I : ℱ.I b₁) (hb₁Hat : ℱ.hat b₁ = b₁) (hb₁R : ℱ.R b₁ a (ℱ.hat a))
    (hb₂I : ℱ.I b₂) (hb₂Hat : ℱ.hat b₂ = b₂)
    (hb₂R : ℱ.R b₂ (ℱ.hat a) (ℱ.hat (ℱ.hat a))) :
    (twoNodeNet ℱ b₁ a b₂).IsConsistent := by
  let _ : PartialOrder F := ℱ.toPartialOrder
  have hRefl : ∀ c : F, ℱ.I c → ℱ.hat c = c → ℱ.R c c c := fun c hcI hcHat ↦ by
    obtain ⟨e, _, heHat, heR⟩ := hFrame.1 c
    rw [hcHat] at heR
    have hec : e ≤ c := (ℱ.le_iff_exists_I_right e c).mpr ⟨c, hcI, heR⟩
    have hce : c ≤ e := by
      have h := (ℱ.hat_anti e c).mp hec
      rwa [hcHat, heHat] at h
    have heq : e = c := le_antisymm hec hce
    exact heq ▸ heR
  rw [FrameNetwork.isConsistent_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i⟩
    fin_cases i
    · exact hb₁I
    · exact hb₂I
  · rintro ⟨i⟩ ⟨j⟩
    fin_cases i <;> fin_cases j
    · exact hb₁Hat.symm
    · exact (ℱ.hat_hat a).symm
    · rfl
    · exact hb₂Hat.symm
  · rintro ⟨i⟩ ⟨j⟩ ⟨k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k
    · exact hRefl b₁ hb₁I hb₁Hat
    · exact hb₁R
    · exact hFrame.2.1 b₁ a hb₁I hb₁Hat hb₁R
    · have h := hFrame.2.2.1 b₂ (ℱ.hat a) hb₂I hb₂Hat hb₂R
      rwa [ℱ.hat_hat a] at h
    · exact hFrame.2.2.1 b₁ a hb₁I hb₁Hat hb₁R
    · exact hFrame.2.1 b₂ (ℱ.hat a) hb₂I hb₂Hat hb₂R
    · have h := hb₂R
      rwa [ℱ.hat_hat a] at h
    · exact hRefl b₂ hb₂I hb₂Hat

private theorem existsWins_two_of_satisfiesPhi2Frame {F : Type u} (ℱ : RelevanceFrame F)
    (hFrame : SatisfiesPhi2Frame ℱ) : ExistsWinsPebbleFrameGame ℱ 2 ⊤ := by
  rw [existsWinsPebbleFrameGame_omega_iff]
  intro a
  obtain ⟨b₁, hb₁I, hb₁Hat, hb₁R⟩ := hFrame.1 a
  obtain ⟨b₂, hb₂I, hb₂Hat, hb₂R⟩ := hFrame.1 (ℱ.hat a)
  let N₀ := twoNodeNet ℱ b₁ a b₂
  have hCons₀ : N₀.IsConsistent :=
    twoNodeNet_isConsistent ℱ hFrame hb₁I hb₁Hat hb₁R hb₂I hb₂Hat hb₂R
  refine ⟨N₀, ⟨0⟩, ⟨1⟩, rfl, (existsWinsPebbleFrameGameInf_iff ℱ 2 N₀).mpr
    ⟨fun M ↦ M.IsConsistent, hCons₀, fun M hConsM ↦ ?_⟩⟩
  rw [pebbleFrameGameStep_iff]
  refine ⟨hConsM, fun N' _ι hBound x y c d hRMin ↦ ?_⟩
  have hSub : Subsingleton N'.nodes := WithinPebbleBound.subsingleton_of_le_two hBound
  have hxy : x = y := Subsingleton.elim x y
  subst hxy
  have hCons' : N'.IsConsistent := hConsM.of_prenetworkHom _ι
  let e : F := N'.label x x
  have heI : ℱ.I e := hCons'.diag_I x
  have heHat : ℱ.hat e = e := (hCons'.label_symm x x).symm
  have hcHatd : c = ℱ.hat d := hFrame.2.2.2 e c d heI heHat hRMin
  have hdHatc : d = ℱ.hat c := by
    rw [hcHatd, ℱ.hat_hat d]
  have hRec : ℱ.R e c (ℱ.hat c) := by
    rw [← hdHatc]
    exact hRMin.r
  obtain ⟨e', he'I, he'Hat, he'R⟩ := hFrame.1 (ℱ.hat c)
  let M' := twoNodeNet ℱ e c e'
  have hConsM' : M'.IsConsistent :=
    twoNodeNet_isConsistent ℱ hFrame heI heHat hRec he'I he'Hat he'R
  let f : FrameNetwork.PrenetworkHom N' M' :=
    { toFun _ := ⟨0⟩
      injective w₁ w₂ _ := Subsingleton.elim w₁ w₂
      map_label w₁ w₂ := by
        rw [Subsingleton.elim w₁ x, Subsingleton.elim w₂ x]
        rfl }
  refine ⟨M', f, ⟨1⟩, rfl, ?_, hConsM'⟩
  change ℱ.hat c = d
  exact hdHatc.symm

/-- Soundness and completeness of the four frame conditions `SatisfiesPhi2Frame` with respect to
the $2$-pebble frame game $G^2(\mathcal{F})$ on any relevance frame $\mathcal{F}$ admitting
minimal witnesses (`main.tex:550-554`). -/
theorem existsWinsPebbleFrameGame_two_iff_satisfiesPhi2Frame {F : Type u} (ℱ : RelevanceFrame F)
    (hMin : let _ : PartialOrder F := ℱ.toPartialOrder
      ∀ a b c : F, ℱ.R a b c → ∃ b' c' : F, b' ≤ b ∧ c' ≤ c ∧ ℱ.RMin a b' c') :
    ExistsWinsPebbleFrameGame ℱ 2 ⊤ ↔ SatisfiesPhi2Frame ℱ :=
  ⟨satisfiesPhi2Frame_of_existsWins_two ℱ hMin, existsWins_two_of_satisfiesPhi2Frame ℱ⟩

/-- **Theorem 1** (`main.tex:546-548`): a bounded cyclic involutive unital $d\ell$-magma `A`
belongs to $\mathsf{wkRA}_2$ if and only if it satisfies the quasiequational theory $\Phi_2$. -/
theorem inWkRA_two_iff_satisfiesPhi2 (A : Type u)
    [CyclicInvolutiveUnitalDLatticeMagma A] :
    InWkRA 2 A ↔ SatisfiesPhi2 A := by
  rw [inWkRA_iff,
    existsWinsPebbleFrameGame_two_iff_satisfiesPhi2Frame (primeFilterFrame A)
      (fun _ _ _ hR ↦ primeFilterFrame_exists_rMin hR),
    satisfiesPhi2_iff_satisfiesPhi2Frame]

/-- Every concrete full weakening relation algebra `WeakeningRel X` over a poset `(X, ≤)`
satisfies $\Phi_2$. -/
theorem weakeningRel_satisfiesPhi2 (X : Type u) [PartialOrder X] :
    SatisfiesPhi2 (WeakeningRel X) := by
  rw [satisfiesPhi2_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S
    rw [WeakeningRel.le_iff_subset]
    rintro ⟨x, y⟩ hmem
    rw [WeakeningRel.mem_inf, WeakeningRel.mem_tilde] at hmem
    rw [zero_def, WeakeningRel.mem_tilde, WeakeningRel.mem_one]
    intro hle
    exact hmem.2 (S.weakening hle (S.weakening le_rfl hmem.1 hle) le_rfl)
  · intro S T
    rw [WeakeningRel.le_iff_subset, WeakeningRel.le_iff_subset]
    refine ⟨fun hST ⟨x, y⟩ hmem ↦ ?_, fun hle ⟨x, y⟩ hxy ↦ ?_⟩
    · rw [WeakeningRel.mem_inf, WeakeningRel.mem_mul] at hmem
      obtain ⟨⟨z, hxz, hzy⟩, _⟩ := hmem
      rw [WeakeningRel.mem_tilde] at hzy
      rw [zero_def, WeakeningRel.mem_tilde, WeakeningRel.mem_one]
      intro hyx
      exact hzy (T.weakening hyx (hST (x, z) hxz) le_rfl)
    · by_contra hnt
      have hmem : (x, x) ∈ (S * ~T) ⊓ (1 : WeakeningRel X) := by
        rw [WeakeningRel.mem_inf, WeakeningRel.mem_mul, WeakeningRel.mem_one]
        exact ⟨⟨y, hxy, (WeakeningRel.mem_tilde T (y, x)).mpr hnt⟩, le_rfl⟩
      have h0 := hle (x, x) hmem
      rw [zero_def, WeakeningRel.mem_tilde, WeakeningRel.mem_one] at h0
      exact h0 le_rfl
  · intro S T U h1 h2
    rw [WeakeningRel.le_iff_subset]
    rintro ⟨x, y⟩ hmem
    rw [WeakeningRel.mem_inf, WeakeningRel.mem_one] at hmem
    rw [zero_def, WeakeningRel.mem_tilde, WeakeningRel.mem_one]
    intro hyx
    obtain ⟨z, hxz, hzy⟩ := (WeakeningRel.mem_mul T U (x, y)).mp (h1 hmem.1)
    have hyz : (y, z) ∈ S * T :=
      (WeakeningRel.mem_mul S T (y, z)).mpr ⟨x, S.weakening hyx hmem.1 hyx, hxz⟩
    exact ((WeakeningRel.mem_tilde U (y, z)).mp (h2 hyz)) hzy
  · intro S T U h1 h2
    rw [WeakeningRel.le_iff_subset]
    rintro ⟨x, y⟩ hmem
    rw [WeakeningRel.mem_inf, WeakeningRel.mem_one] at hmem
    rw [zero_def, WeakeningRel.mem_tilde, WeakeningRel.mem_one]
    intro hyx
    obtain ⟨z, hxz, hzy⟩ := (WeakeningRel.mem_mul T U (x, y)).mp (h1 hmem.1)
    have hzx : (z, x) ∈ U * S :=
      (WeakeningRel.mem_mul U S (z, x)).mpr ⟨y, hzy, S.weakening hyx hmem.1 hyx⟩
    exact ((WeakeningRel.mem_tilde T (z, x)).mp (h2 hzx)) hxz
  · intro S T U V h1 h2
    rw [WeakeningRel.le_iff_subset] at h2 ⊢
    rintro ⟨x, y⟩ hmem
    rw [WeakeningRel.mem_inf] at hmem
    have hxy : x ≤ y := (WeakeningRel.mem_one (x, y)).mp hmem.2
    rw [zero_def, WeakeningRel.mem_tilde, WeakeningRel.mem_one]
    intro hyx
    obtain ⟨z, hxz, hzy⟩ := (WeakeningRel.mem_mul T U (x, y)).mp (h1 hmem.1)
    by_cases hzx : (z, x) ∈ V
    · have hTV : (x, y) ∈ T * V :=
        (WeakeningRel.mem_mul T V (x, y)).mpr ⟨z, hxz, V.weakening le_rfl hzx hxy⟩
      have h0 := h2 (x, y) ((WeakeningRel.mem_sup _ _ (x, y)).mpr (Or.inl ⟨⟨hmem.1, hmem.2⟩, hTV⟩))
      rw [zero_def, WeakeningRel.mem_tilde, WeakeningRel.mem_one] at h0
      exact h0 hyx
    · have hVU : (x, y) ∈ ~V * U :=
        (WeakeningRel.mem_mul (~V) U (x, y)).mpr
          ⟨z, (WeakeningRel.mem_tilde V (x, z)).mpr hzx, hzy⟩
      have h0 := h2 (x, y) ((WeakeningRel.mem_sup _ _ (x, y)).mpr (Or.inr ⟨⟨hmem.2, hmem.1⟩, hVU⟩))
      rw [zero_def, WeakeningRel.mem_tilde, WeakeningRel.mem_one] at h0
      exact h0 hyx

/-- Non-vacuity witness for **Theorem 1**: `WeakeningRel PUnit` is nontrivial and satisfies both
`SatisfiesPhi2` and `InWkRA 2`. -/
theorem weakeningRel_punit_nontrivial_satisfiesPhi2_inWkRA_two :
    Nontrivial (WeakeningRel PUnit.{1}) ∧
      SatisfiesPhi2 (WeakeningRel PUnit.{1}) ∧
      InWkRA 2 (WeakeningRel PUnit.{1}) := by
  have hNontriv : Nontrivial (WeakeningRel PUnit.{1}) :=
    ⟨⟨⊥, ⊤, fun h ↦ (WeakeningRel.mem_bot (PUnit.unit, PUnit.unit)).mp (h ▸ trivial)⟩⟩
  have hPhi2 : SatisfiesPhi2 (WeakeningRel PUnit.{1}) := weakeningRel_satisfiesPhi2 PUnit.{1}
  exact ⟨hNontriv, hPhi2, (inWkRA_two_iff_satisfiesPhi2 (WeakeningRel PUnit.{1})).mpr hPhi2⟩

end Theorem1

end Papers.arxiv_2301_02213
