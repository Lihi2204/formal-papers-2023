module

public import Mathlib.FieldTheory.Finite.GaloisField
public import «Papers».arxiv_2306_14342.Automorphisms
public import «Papers».arxiv_2306_14342.DualContainingBCH
public import «Papers».arxiv_2306_14342.SelfDualCyclic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, "New Euclidean and Hermitian
   Self-Dual Cyclic Codes with Square-Root-Like Minimum Distances", arXiv:2306.14342 (v1),
   https://arxiv.org/abs/2306.14342. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.14342/README.md.
-/

/-!
# Section 4 Automorphism-Subgroup Counterexamples

This module formalizes compiling counterexamples to the Section 4 claim in Hao Chen, *"New
Euclidean and Hermitian Self-Dual Cyclic Codes with Square-Root-Like Minimum Distances"*
(`arXiv:2306.14342v1`, `main.tex:156`) that the
permutation automorphism groups of the constructed codes ${\bf C}_1$ contain
${\bf Z}_{n/2} \times {\bf Z}_{n/2}$:

1. `no_injective_zmod_nine_prod_perm_fin_nine`: $\mathbb{Z}_9 \times \mathbb{Z}_9$ does not embed
   into $S_9 = \mathrm{Equiv.Perm}\,(\mathrm{Fin}\,9)$.
2. `no_injective_zmod_nine_prod_plotkinAut_nine`: over any field $F$, $\mathbb{Z}_9 \times
   \mathbb{Z}_9$ does not embed into `permutationAut (plotkinCode (⊤ : LinearCode F (Fin 9)) ⊥)`.
3. `no_injective_zmod_nine_prod_cyclicCode_eighteen`: over any characteristic-$2$ field $F$,
   $\mathbb{Z}_9 \times \mathbb{Z}_9$ does not embed into
   `permutationAut (cyclicCodeOfGenPoly 18 (X ^ 9 - 1))`.
4. `theorem_4_1_erratum_n_eighteen` and `theorem_4_2_erratum_n_eighteen`: concrete
   instantiations over $\mathbb{F}_4$ at $m = 3, \mu = 7$ ($n_0 = 9, n = 18$) where both
   constructions produce `cyclicCodeOfGenPoly 18 (X ^ 9 - 1)`, whose permutation automorphism group
   does not contain $\mathbb{Z}_9 \times \mathbb{Z}_9$.
5. `leftBlockShiftPerm_not_mem_cor_4_1_63` and `leftBlockShiftPerm_not_mem_cor_4_2_63`: at
   $n_0 = 63, n = 126$ over $\mathbb{F}_4$, the left-half shift `leftBlockShiftPerm 63` fails to
   preserve the Plotkin codes of Corollaries 4.1 and 4.2 (witnessed at defining-set gap $j = 21$).
-/

public section

namespace Papers.arxiv_2306_14342

open Finset Module Polynomial TauCeti

/-! ### Non-embedding of $\mathbb{Z}_9 \times \mathbb{Z}_9$ into $S_9$ and the $n = 18$ codes -/

section NonEmbeddingNine

private lemma perm_pow_mul_eq_self {α : Type*} (σ : Equiv.Perm α) (x : α) (d k : ℕ)
    (h : (σ ^ d) x = x) : (σ ^ (d * k)) x = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, h, ih]

private lemma perm_pow_gcd_eq_self {α : Type*} (σ : Equiv.Perm α) (x : α) :
    ∀ n a b : ℕ, a + b ≤ n → (σ ^ a) x = x → (σ ^ b) x = x → (σ ^ Nat.gcd a b) x = x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hab ha hb
    rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | ha_pos
    · simpa using hb
    · rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb_pos
      · simpa using ha
      · by_cases hle : a ≤ b
        · have hsub : (σ ^ (b - a)) x = x := by
            have heq : (σ ^ (b - a)) ((σ ^ a) x) = (σ ^ b) x := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle]
            rwa [ha, hb] at heq
          have hg : Nat.gcd a b = Nat.gcd a (b - a) := by
            refine Nat.dvd_antisymm
              (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
                (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
              (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_)
            conv_rhs => rw [← Nat.sub_add_cancel hle]
            exact Nat.dvd_add (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
          rw [hg]
          exact ih (a + (b - a)) (by omega) a (b - a) le_rfl ha hsub
        · have hlt : b ≤ a := by omega
          have hsub : (σ ^ (a - b)) x = x := by
            have heq : (σ ^ (a - b)) ((σ ^ b) x) = (σ ^ a) x := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hlt]
            rwa [hb, ha] at heq
          have hg : Nat.gcd a b = Nat.gcd (a - b) b := by
            refine Nat.dvd_antisymm
              (Nat.dvd_gcd (Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
                (Nat.gcd_dvd_right _ _))
              (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
            conv_rhs => rw [← Nat.sub_add_cancel hlt]
            exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
          rw [hg]
          exact ih ((a - b) + b) (by omega) (a - b) b le_rfl hsub hb

/-- There is no injective group homomorphism from
$\mathrm{Multiplicative}(\mathbb{Z}_9) \times \mathrm{Multiplicative}(\mathbb{Z}_9)$ into
`Equiv.Perm (Fin 9)`. -/
theorem no_injective_zmod_nine_prod_perm_fin_nine
    (φ : Multiplicative (ZMod 9) × Multiplicative (ZMod 9) →* Equiv.Perm (Fin 9)) :
    ¬ Function.Injective φ := by
  intro hinj
  let g₁ : Multiplicative (ZMod 9) × Multiplicative (ZMod 9) := (Multiplicative.ofAdd 1, 1)
  let g₂ : Multiplicative (ZMod 9) × Multiplicative (ZMod 9) := (1, Multiplicative.ofAdd 1)
  let σ : Equiv.Perm (Fin 9) := φ g₁
  let τ : Equiv.Perm (Fin 9) := φ g₂
  have hg₁_pow9 : g₁ ^ 9 = 1 := by
    apply Prod.ext
    · apply Multiplicative.toAdd.injective
      simp only [Prod.pow_fst, toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat, Prod.fst_one, toAdd_one]
      decide
    · simp [g₁]
  have hσ_pow9 : σ ^ 9 = 1 := by
    change φ g₁ ^ 9 = 1
    rw [← map_pow, hg₁_pow9, map_one]
  have hσ_ne3 : σ ^ 3 ≠ 1 := by
    intro h3
    have hpow3 : φ (g₁ ^ 3) = φ 1 := by rw [map_pow, h3, map_one]
    have heq := hinj hpow3
    have hfst := congrArg (fun p : Multiplicative (ZMod 9) × Multiplicative (ZMod 9) ↦ p.1.toAdd)
      heq
    have hfst' : (3 : ZMod 9) = 0 := by
      simpa [g₁, toAdd_pow, nsmul_eq_mul] using hfst
    exact absurd hfst' (by decide)
  have hcomm : Commute σ τ := by
    have hg_comm : g₁ * g₂ = g₂ * g₁ := by
      apply Prod.ext <;> simp [g₁, g₂]
    change φ g₁ * φ g₂ = φ g₂ * φ g₁
    rw [← map_mul, ← map_mul, hg_comm]
  have horbit : ∃ x : Fin 9, Function.Injective (fun k : Fin 9 ↦ (σ ^ k.val) x) := by
    by_contra hall
    push Not at hall
    have hfix3 : ∀ x : Fin 9, (σ ^ 3) x = x := by
      intro x
      have hninj := hall x
      rw [Function.Injective] at hninj
      push Not at hninj
      obtain ⟨a, b, hab, hne⟩ := hninj
      have hdiff_pos : ∃ d₀ : ℕ, 1 ≤ d₀ ∧ d₀ < 9 ∧ (σ ^ d₀) x = x := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨b.val - a.val, Nat.sub_pos_of_lt hlt, by omega, ?_⟩
          refine (σ ^ a.val).injective ?_
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
          exact hab.symm
        · refine ⟨a.val - b.val, Nat.sub_pos_of_lt hgt, by omega, ?_⟩
          refine (σ ^ b.val).injective ?_
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le]
          exact hab
      obtain ⟨d₀, hd₀_pos, hd₀_lt, hd₀_eq⟩ := hdiff_pos
      have h9x : (σ ^ 9) x = x := by rw [hσ_pow9, Equiv.Perm.one_apply]
      have hgcd_eq := perm_pow_gcd_eq_self σ x (d₀ + 9) d₀ 9 le_rfl hd₀_eq h9x
      have hdvd9 : Nat.gcd d₀ 9 ∣ 9 := Nat.gcd_dvd_right d₀ 9
      have hle_d₀ : Nat.gcd d₀ 9 ≤ d₀ := Nat.gcd_le_left 9 hd₀_pos
      have hle9 : Nat.gcd d₀ 9 ≤ 9 := Nat.gcd_le_right d₀ (by decide)
      have hdiv3 : Nat.gcd d₀ 9 ∣ 3 := by
        interval_cases hd : Nat.gcd d₀ 9 <;> norm_num at hdvd9 <;> omega
      rcases hdiv3 with ⟨k, hk⟩
      rw [hk]
      exact perm_pow_mul_eq_self σ x (Nat.gcd d₀ 9) k hgcd_eq
    exact hσ_ne3 (Equiv.Perm.ext hfix3)
  obtain ⟨x, hx_inj⟩ := horbit
  obtain ⟨r, hr⟩ := (Finite.injective_iff_bijective.mp hx_inj).2 (τ x)
  have hr' : τ x = (σ ^ r.val) x := hr.symm
  have hτ_eq : τ = σ ^ r.val := by
    refine Equiv.Perm.ext fun y ↦ ?_
    obtain ⟨m, rfl⟩ := (Finite.injective_iff_bijective.mp hx_inj).2 y
    calc τ ((σ ^ m.val) x)
        = (τ * σ ^ m.val) x := rfl
      _ = (σ ^ m.val * τ) x := by rw [(hcomm.symm.pow_right m.val).eq]
      _ = (σ ^ m.val) (τ x) := Equiv.Perm.mul_apply _ _ x
      _ = (σ ^ m.val) ((σ ^ r.val) x) := by rw [hr']
      _ = (σ ^ (m.val + r.val)) x := by rw [← Equiv.Perm.mul_apply, ← pow_add]
      _ = (σ ^ (r.val + m.val)) x := by rw [add_comm]
      _ = (σ ^ r.val) ((σ ^ m.val) x) := by rw [pow_add, Equiv.Perm.mul_apply]
  have heq_φ : φ g₂ = φ (g₁ ^ r.val) := by rw [map_pow]; exact hτ_eq
  have heq_g : g₂ = g₁ ^ r.val := hinj heq_φ
  have hsnd := congrArg (fun p : Multiplicative (ZMod 9) × Multiplicative (ZMod 9) ↦ p.2.toAdd)
    heq_g
  have hsnd' : (1 : ZMod 9) = 0 := by simpa [g₁, g₂] using hsnd
  exact absurd hsnd' (by decide)

private lemma halfSwapPerm_symm9 : (halfSwapPerm 9).symm = halfSwapPerm 9 :=
  Equiv.ext fun x ↦ (Equiv.symm_apply_eq _).mpr (halfSwapPerm_self_apply 9 x).symm

private lemma halfSwapPerm_inl9 (j : Fin 9) :
    halfSwapPerm 9 (finSumEquivFinTwoMul 9 (Sum.inl j)) =
      finSumEquivFinTwoMul 9 (Sum.inr j) := by
  let v : Fin 9 → ℤ := Pi.single j 1
  have hswap := congrFun (plotkinWord_halfSwapPerm (0 : Fin 9 → ℤ) v)
    (finSumEquivFinTwoMul 9 (Sum.inl j))
  simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    halfSwapPerm_symm9] at hswap
  rw [plotkinWord_inl, zero_add] at hswap
  dsimp only [v] at hswap
  rw [Pi.single_eq_same] at hswap
  set i' := halfSwapPerm 9 (finSumEquivFinTwoMul 9 (Sum.inl j))
  obtain ⟨k | k, hk⟩ := (finSumEquivFinTwoMul 9).surjective i'
  · rw [← hk, plotkinWord_inl, Pi.zero_apply] at hswap
    exact absurd hswap zero_ne_one
  · rw [← hk, plotkinWord_inr, Pi.zero_apply, zero_add] at hswap
    by_cases hkj : k = j
    · subst hkj; exact hk.symm
    · simp only [Pi.single_apply, hkj, ↓reduceIte] at hswap
      exact absurd hswap zero_ne_one

private lemma halfSwapPerm_inr9 (j : Fin 9) :
    halfSwapPerm 9 (finSumEquivFinTwoMul 9 (Sum.inr j)) =
      finSumEquivFinTwoMul 9 (Sum.inl j) := by
  have h := halfSwapPerm_self_apply 9 (finSumEquivFinTwoMul 9 (Sum.inl j))
  rwa [halfSwapPerm_inl9] at h

private lemma halfSwapPerm_ne_self (i : Fin 18) : halfSwapPerm 9 i ≠ i := by
  obtain ⟨j | j, rfl⟩ := (finSumEquivFinTwoMul 9).surjective i
  · rw [halfSwapPerm_inl9]
    simp
  · rw [halfSwapPerm_inr9]
    simp

private def blockIdx9 (i : Fin 18) : Fin 9 :=
  ((finSumEquivFinTwoMul 9).symm i).elim id id

private lemma blockIdx9_inl (j : Fin 9) :
    blockIdx9 (finSumEquivFinTwoMul 9 (Sum.inl j)) = j := by
  simp [blockIdx9]

private lemma blockIdx9_inr (j : Fin 9) :
    blockIdx9 (finSumEquivFinTwoMul 9 (Sum.inr j)) = j := by
  simp [blockIdx9]

private lemma blockIdx9_halfSwapPerm (i : Fin 18) :
    blockIdx9 (halfSwapPerm 9 i) = blockIdx9 i := by
  obtain ⟨j | j, rfl⟩ := (finSumEquivFinTwoMul 9).surjective i
  · rw [halfSwapPerm_inl9, blockIdx9_inr, blockIdx9_inl]
  · rw [halfSwapPerm_inr9, blockIdx9_inl, blockIdx9_inr]

private lemma blockIdx9_eq_iff (i₁ i₂ : Fin 18) :
    blockIdx9 i₁ = blockIdx9 i₂ ↔ i₁ = i₂ ∨ i₁ = halfSwapPerm 9 i₂ := by
  obtain ⟨j₁ | j₁, rfl⟩ := (finSumEquivFinTwoMul 9).surjective i₁ <;>
    obtain ⟨j₂ | j₂, rfl⟩ := (finSumEquivFinTwoMul 9).surjective i₂
  · rw [blockIdx9_inl, blockIdx9_inl, halfSwapPerm_inl9]; simp
  · rw [blockIdx9_inl, blockIdx9_inr, halfSwapPerm_inr9]; simp
  · rw [blockIdx9_inr, blockIdx9_inl, halfSwapPerm_inl9]; simp
  · rw [blockIdx9_inr, blockIdx9_inr, halfSwapPerm_inr9]; simp

private lemma mem_plotkinCode_top_bot_iff {F : Type*} [Field F] {w : Fin 18 → F} :
    w ∈ plotkinCode (⊤ : LinearCode F (Fin 9)) ⊥ ↔ ∀ i : Fin 18, w (halfSwapPerm 9 i) = w i := by
  constructor
  · intro hw i
    obtain ⟨u, _, v, hv, rfl⟩ := mem_plotkinCode_iff.mp hw
    rw [Submodule.mem_bot] at hv
    subst hv
    obtain ⟨j | j, rfl⟩ := (finSumEquivFinTwoMul 9).surjective i
    · rw [halfSwapPerm_inl9, plotkinWord_inr, plotkinWord_inl, Pi.zero_apply, add_zero]
    · rw [halfSwapPerm_inr9, plotkinWord_inl, plotkinWord_inr, Pi.zero_apply, add_zero]
  · intro hall
    let u : Fin 9 → F := fun j ↦ w (finSumEquivFinTwoMul 9 (Sum.inl j))
    have hw_eq : w = plotkinWord u 0 := by
      ext i
      obtain ⟨j | j, rfl⟩ := (finSumEquivFinTwoMul 9).surjective i
      · rw [plotkinWord_inl]
      · have hswap := hall (finSumEquivFinTwoMul 9 (Sum.inl j))
        rw [halfSwapPerm_inl9] at hswap
        rw [plotkinWord_inr, Pi.zero_apply, add_zero]
        exact hswap
    rw [hw_eq]
    exact plotkinWord_mem_plotkinCode Submodule.mem_top (Submodule.zero_mem ⊥)

private lemma funCongrLeft_symm_injective (F : Type*) [Field F] {m : ℕ} :
    Function.Injective (fun π : Equiv.Perm (Fin m) ↦ LinearEquiv.funCongrLeft F F π.symm) := by
  intro π₁ π₂ h
  refine Equiv.Perm.ext fun i ↦ ?_
  let eᵢ : Fin m → F := Pi.single i 1
  have hev := congrArg (fun L : (Fin m → F) ≃ₗ[F] (Fin m → F) ↦ L eᵢ (π₁ i)) h
  simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    Equiv.symm_apply_apply] at hev
  have h1 : eᵢ i = 1 := Pi.single_eq_same i 1
  rw [h1] at hev
  by_contra hne
  have hne' : π₂.symm (π₁ i) ≠ i := fun hsymm ↦ hne ((Equiv.symm_apply_eq _).mp hsymm)
  have h0 : eᵢ (π₂.symm (π₁ i)) = 0 := Pi.single_eq_of_ne hne' 1
  rw [h0] at hev
  exact one_ne_zero hev

private lemma funCongrLeft_symm_mul_perm {R ι : Type*} [Ring R] (π₁ π₂ : Equiv.Perm ι) :
    LinearEquiv.funCongrLeft R R (π₁ * π₂).symm =
      LinearEquiv.funCongrLeft R R π₁.symm * LinearEquiv.funCongrLeft R R π₂.symm := by
  ext w i
  simp only [mul_apply_eq_comp, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  rw [← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
    Equiv.Perm.inv_def]

private noncomputable def permOfPlotkinAut {F : Type*} [Field F]
    (g : permutationAut (plotkinCode (⊤ : LinearCode F (Fin 9)) ⊥)) : Equiv.Perm (Fin 18) :=
  Classical.choose (mem_permutationGroup.mp (mem_permutationAut.mp g.2).1)

private lemma funCongrLeft_permOfPlotkinAut {F : Type*} [Field F]
    (g : permutationAut (plotkinCode (⊤ : LinearCode F (Fin 9)) ⊥)) :
    LinearEquiv.funCongrLeft F F (permOfPlotkinAut g).symm =
      (g : (Fin 18 → F) ≃ₗ[F] (Fin 18 → F)) :=
  Classical.choose_spec (mem_permutationGroup.mp (mem_permutationAut.mp g.2).1)

private lemma permOfPlotkinAut_one {F : Type*} [Field F] :
    permOfPlotkinAut (1 : permutationAut (plotkinCode (⊤ : LinearCode F (Fin 9)) ⊥)) = 1 := by
  apply funCongrLeft_symm_injective F
  dsimp only
  rw [funCongrLeft_permOfPlotkinAut]
  ext w i
  simp [Equiv.Perm.one_def]

private lemma permOfPlotkinAut_mul {F : Type*} [Field F]
    (g₁ g₂ : permutationAut (plotkinCode (⊤ : LinearCode F (Fin 9)) ⊥)) :
    permOfPlotkinAut (g₁ * g₂) = permOfPlotkinAut g₁ * permOfPlotkinAut g₂ := by
  apply funCongrLeft_symm_injective F
  dsimp only
  rw [funCongrLeft_permOfPlotkinAut, Subgroup.coe_mul, funCongrLeft_symm_mul_perm,
    funCongrLeft_permOfPlotkinAut, funCongrLeft_permOfPlotkinAut]

private lemma commute_permOfPlotkinAut_halfSwapPerm {F : Type*} [Field F]
    (g : permutationAut (plotkinCode (⊤ : LinearCode F (Fin 9)) ⊥)) :
    Commute (permOfPlotkinAut g) (halfSwapPerm 9) := by
  classical
  refine Equiv.Perm.ext fun j ↦ ?_
  change permOfPlotkinAut g (halfSwapPerm 9 j) = halfSwapPerm 9 (permOfPlotkinAut g j)
  let w : Fin 18 → F := fun k ↦ if blockIdx9 k = blockIdx9 j then 1 else 0
  have hw_mem : w ∈ plotkinCode (⊤ : LinearCode F (Fin 9)) ⊥ := by
    rw [mem_plotkinCode_top_bot_iff]
    intro i
    dsimp only [w]
    rw [blockIdx9_halfSwapPerm]
  have hgw_mem : (g : (Fin 18 → F) ≃ₗ[F] (Fin 18 → F)) w ∈
      plotkinCode (⊤ : LinearCode F (Fin 9)) ⊥ :=
    apply_mem_of_mem_permutationAut g.2 hw_mem
  rw [mem_plotkinCode_top_bot_iff] at hgw_mem
  have h1 := hgw_mem (permOfPlotkinAut g j)
  rw [← funCongrLeft_permOfPlotkinAut g] at h1
  simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    Equiv.symm_apply_apply] at h1
  have hwj : w j = 1 := by simp [w]
  rw [hwj] at h1
  have hblock : blockIdx9 ((permOfPlotkinAut g).symm (halfSwapPerm 9 (permOfPlotkinAut g j))) =
      blockIdx9 j := by
    by_contra hne
    have h0 : w ((permOfPlotkinAut g).symm (halfSwapPerm 9 (permOfPlotkinAut g j))) = 0 := by
      simp [w, hne]
    rw [h0] at h1
    exact zero_ne_one h1
  rcases (blockIdx9_eq_iff _ _).mp hblock with hsame | htwin
  · have hfix := congrArg (permOfPlotkinAut g) hsame
    rw [Equiv.apply_symm_apply] at hfix
    exact absurd hfix (halfSwapPerm_ne_self _)
  · have hres := congrArg (permOfPlotkinAut g) htwin
    rw [Equiv.apply_symm_apply] at hres
    exact hres.symm

private lemma blockIdx9_permOfPlotkinAut_eq_of_eq {F : Type*} [Field F]
    (g : permutationAut (plotkinCode (⊤ : LinearCode F (Fin 9)) ⊥)) {i₁ i₂ : Fin 18}
    (h : blockIdx9 i₁ = blockIdx9 i₂) :
    blockIdx9 (permOfPlotkinAut g i₁) = blockIdx9 (permOfPlotkinAut g i₂) := by
  rw [blockIdx9_eq_iff] at h ⊢
  rcases h with rfl | rfl
  · left; rfl
  · right
    exact congrFun (congrArg DFunLike.coe (commute_permOfPlotkinAut_halfSwapPerm g).eq) i₂

private lemma blockIdx9_permOfPlotkinAut_symm_eq_of_eq {F : Type*} [Field F]
    (g : permutationAut (plotkinCode (⊤ : LinearCode F (Fin 9)) ⊥)) {i₁ i₂ : Fin 18}
    (h : blockIdx9 i₁ = blockIdx9 i₂) :
    blockIdx9 ((permOfPlotkinAut g).symm i₁) = blockIdx9 ((permOfPlotkinAut g).symm i₂) := by
  rw [blockIdx9_eq_iff] at h ⊢
  rcases h with rfl | rfl
  · left; rfl
  · right
    have hcomm : Commute (permOfPlotkinAut g).symm (halfSwapPerm 9) :=
      (commute_permOfPlotkinAut_halfSwapPerm g).inv_left
    exact congrFun (congrArg DFunLike.coe hcomm.eq) i₂

private noncomputable def plotkinNineBlockPermHom (F : Type*) [Field F] :
    permutationAut (plotkinCode (⊤ : LinearCode F (Fin 9)) ⊥) →* Equiv.Perm (Fin 9) where
  toFun g :=
    { toFun := fun j ↦ blockIdx9 (permOfPlotkinAut g (finSumEquivFinTwoMul 9 (Sum.inl j)))
      invFun := fun j ↦
        blockIdx9 ((permOfPlotkinAut g).symm (finSumEquivFinTwoMul 9 (Sum.inl j)))
      left_inv := fun j ↦ by
        dsimp only
        have h1 : blockIdx9 (finSumEquivFinTwoMul 9 (Sum.inl (blockIdx9
            (permOfPlotkinAut g (finSumEquivFinTwoMul 9 (Sum.inl j)))))) =
            blockIdx9 (permOfPlotkinAut g (finSumEquivFinTwoMul 9 (Sum.inl j))) := by
          rw [blockIdx9_inl]
        rw [blockIdx9_permOfPlotkinAut_symm_eq_of_eq g h1, Equiv.symm_apply_apply, blockIdx9_inl]
      right_inv := fun j ↦ by
        dsimp only
        have h1 : blockIdx9 (finSumEquivFinTwoMul 9 (Sum.inl (blockIdx9
            ((permOfPlotkinAut g).symm (finSumEquivFinTwoMul 9 (Sum.inl j)))))) =
            blockIdx9 ((permOfPlotkinAut g).symm (finSumEquivFinTwoMul 9 (Sum.inl j))) := by
          rw [blockIdx9_inl]
        rw [blockIdx9_permOfPlotkinAut_eq_of_eq g h1, Equiv.apply_symm_apply, blockIdx9_inl] }
  map_one' := by
    refine Equiv.Perm.ext fun j ↦ ?_
    change blockIdx9 (permOfPlotkinAut 1 (finSumEquivFinTwoMul 9 (Sum.inl j))) = j
    rw [permOfPlotkinAut_one, Equiv.Perm.one_apply, blockIdx9_inl]
  map_mul' g₁ g₂ := by
    refine Equiv.Perm.ext fun j ↦ ?_
    have h1 : blockIdx9 (finSumEquivFinTwoMul 9 (Sum.inl (blockIdx9
        (permOfPlotkinAut g₂ (finSumEquivFinTwoMul 9 (Sum.inl j)))))) =
        blockIdx9 (permOfPlotkinAut g₂ (finSumEquivFinTwoMul 9 (Sum.inl j))) := by
      rw [blockIdx9_inl]
    change blockIdx9 (permOfPlotkinAut (g₁ * g₂) (finSumEquivFinTwoMul 9 (Sum.inl j))) =
      blockIdx9 (permOfPlotkinAut g₁ (finSumEquivFinTwoMul 9 (Sum.inl (blockIdx9
        (permOfPlotkinAut g₂ (finSumEquivFinTwoMul 9 (Sum.inl j)))))))
    rw [blockIdx9_permOfPlotkinAut_eq_of_eq g₁ h1, permOfPlotkinAut_mul, Equiv.Perm.mul_apply]

private lemma sq_eq_one_of_plotkinNineBlockPermHom_eq_one {F : Type*} [Field F]
    {g : permutationAut (plotkinCode (⊤ : LinearCode F (Fin 9)) ⊥)}
    (hg : plotkinNineBlockPermHom F g = 1) : g ^ 2 = 1 := by
  have hpi_sq : permOfPlotkinAut g ^ 2 = 1 := by
    refine Equiv.Perm.ext fun i ↦ ?_
    rw [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    have hi : blockIdx9 (permOfPlotkinAut g i) = blockIdx9 i := by
      have hsub : blockIdx9 i = blockIdx9 (finSumEquivFinTwoMul 9 (Sum.inl (blockIdx9 i))) := by
        rw [blockIdx9_inl]
      rw [blockIdx9_permOfPlotkinAut_eq_of_eq g hsub]
      have hgj := congrArg (fun π : Equiv.Perm (Fin 9) ↦ π (blockIdx9 i)) hg
      simpa [plotkinNineBlockPermHom] using hgj
    rcases (blockIdx9_eq_iff _ _).mp hi with hsame | htwin
    · rw [hsame, hsame]
    · have hcomm :
          permOfPlotkinAut g (halfSwapPerm 9 i) = halfSwapPerm 9 (permOfPlotkinAut g i) := by
        simpa [Equiv.Perm.mul_apply] using
          congrFun (congrArg DFunLike.coe (commute_permOfPlotkinAut_halfSwapPerm g).eq) i
      calc permOfPlotkinAut g (permOfPlotkinAut g i)
          = permOfPlotkinAut g (halfSwapPerm 9 i) := congrArg (permOfPlotkinAut g) htwin
        _ = halfSwapPerm 9 (permOfPlotkinAut g i) := hcomm
        _ = halfSwapPerm 9 (halfSwapPerm 9 i) := congrArg (halfSwapPerm 9) htwin
        _ = i := halfSwapPerm_self_apply 9 i
  apply Subtype.ext
  rw [Subgroup.coe_pow, Subgroup.coe_one, ← funCongrLeft_permOfPlotkinAut g,
    sq, ← funCongrLeft_symm_mul_perm, ← sq, hpi_sq]
  ext w i
  simp [Equiv.Perm.one_def]

/-- Over any field $F$, there is no injective group homomorphism from
$\mathrm{Multiplicative}(\mathbb{Z}_9) \times \mathrm{Multiplicative}(\mathbb{Z}_9)$ into
`permutationAut (plotkinCode (⊤ : LinearCode F (Fin 9)) ⊥)`. -/
theorem no_injective_zmod_nine_prod_plotkinAut_nine (F : Type*) [Field F]
    (φ : Multiplicative (ZMod 9) × Multiplicative (ZMod 9) →*
      permutationAut (plotkinCode (⊤ : LinearCode F (Fin 9)) ⊥)) :
    ¬ Function.Injective φ := by
  intro hinj
  have hinj_block : Function.Injective ((plotkinNineBlockPermHom F).comp φ) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hpow9 : x ^ 9 = 1 := by
      rcases x with ⟨a, b⟩
      apply Prod.ext
      · apply Multiplicative.toAdd.injective
        simp only [Prod.pow_mk, toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat, Prod.fst_one, toAdd_one]
        rw [show (9 : ZMod 9) = 0 by decide, zero_mul]
      · apply Multiplicative.toAdd.injective
        simp only [Prod.pow_mk, toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat, Prod.snd_one, toAdd_one]
        rw [show (9 : ZMod 9) = 0 by decide, zero_mul]
    have hsq : (φ x) ^ 2 = 1 := sq_eq_one_of_plotkinNineBlockPermHom_eq_one hx
    have h9 : (φ x) ^ 9 = 1 := by rw [← map_pow, hpow9, map_one]
    have h1 : φ x = 1 := by
      calc φ x = ((φ x) ^ 2) ^ 4 * φ x := by rw [hsq, one_pow, one_mul]
        _ = (φ x) ^ 9 := by rw [← pow_mul, ← pow_succ]
        _ = 1 := h9
    exact hinj (h1.trans (map_one φ).symm)
  exact no_injective_zmod_nine_prod_perm_fin_nine ((plotkinNineBlockPermHom F).comp φ) hinj_block

/-- Over any characteristic-$2$ field $F$, the repeated-root cyclic code
`cyclicCodeOfGenPoly 18 (Polynomial.X ^ 9 - 1 : F[X])` has no injective group homomorphism from
$\mathrm{Multiplicative}(\mathbb{Z}_9) \times \mathrm{Multiplicative}(\mathbb{Z}_9)$ into its
permutation automorphism group. -/
theorem no_injective_zmod_nine_prod_cyclicCode_eighteen (F : Type*) [Field F] [CharP F 2]
    (φ : Multiplicative (ZMod 9) × Multiplicative (ZMod 9) →*
      permutationAut (cyclicCodeOfGenPoly 18 (Polynomial.X ^ 9 - 1 : F[X]))) :
    ¬ Function.Injective φ := by
  intro hinj
  have _ : NeZero 9 := ⟨by decide⟩
  have hpeq : IsPermutationEquivalent (cyclicCodeOfGenPoly 18 (Polynomial.X ^ 9 - 1 : F[X]))
      (plotkinCode (⊤ : LinearCode F (Fin 9)) ⊥) := by
    have hv := vanLint_isPermutationEquivalent (F := F) (n := 9) (by decide)
      (g₁ := 1) (g₂ := Polynomial.X ^ 9 - 1) (by simp)
    rw [one_pow, one_mul, cyclicCodeOfGenPoly_one, cyclicCodeOfGenPoly_X_pow_sub_one] at hv
    exact hv.symm
  obtain ⟨ψ, hψ⟩ := exists_injective_hom_of_isPermutationEquivalent hpeq ⟨φ, hinj⟩
  exact no_injective_zmod_nine_prod_plotkinAut_nine F ψ hψ

end NonEmbeddingNine

/-! ### Instantiations for Theorems 4.1 & 4.2 and Corollaries 4.1 & 4.2 -/

section Section4Counterexamples

private local instance instFactPrimeTwoErrata : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma exists_isPrimitiveRoot_9_galoisField :
    ∃ α : (Polynomial.X ^ 9 - 1 : (GaloisField 2 2)[X]).SplittingField,
      IsPrimitiveRoot α 9 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have _ : NeZero 9 := ⟨by decide⟩
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  have hcop : (Fintype.card (GaloisField 2 2)).Coprime 9 := by rw [hcard]; decide
  exact exists_isPrimitiveRoot_splittingField (GaloisField 2 2) hcop

/-- **Section 4 automorphism erratum for Theorem 4.1**
(`main.tex:156`):
at $s = 2, m = 3, \mu = 7$ ($n_0 = 9, n = 18$) over $\mathbb{F}_4 = \mathrm{GaloisField}\,2\,2$,
there is a primitive $9$-th root of unity $\alpha$ in the splitting field of $X^9 - 1$ over
$\mathbb{F}_4$, and the BCH parameters give $\delta = (4^2 - 4)/7 = 1$, ${\bf T} = \emptyset$,
${\bf C} = \top$, ${\bf C}^\perp = \bot$, and ${\bf C}_1 = {\bf C}_{X^9 - 1} \subseteq
\mathbb{F}_4^{18}$. Neither `plotkinCode C C.euclideanDual` nor ${\bf C}_1$ admits an injective
group homomorphism from $\mathbb{Z}_{n/2} \times \mathbb{Z}_{n/2} = \mathbb{Z}_9 \times
\mathbb{Z}_9$ into its permutation automorphism group. -/
theorem theorem_4_1_erratum_n_eighteen :
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    let _ : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
    ∃ α : (Polynomial.X ^ 9 - 1 : (GaloisField 2 2)[X]).SplittingField,
      IsPrimitiveRoot α 9 ∧
      let δ := ((2 ^ 2) ^ ((3 + 1) / 2) - 2 ^ 2) / 7
      let T := bchDefiningSet 9 (Fintype.card (GaloisField 2 2)) δ
      let g₁ := genPolyOfDefiningSet (GaloisField 2 2) α T
      let C := cyclicCodeOfGenPoly 9 g₁
      let C₁ := cyclicCodeOfGenPoly 18 (g₁ ^ 2 * (Polynomial.X ^ 9 - 1))
      δ = 1 ∧
        C = ⊤ ∧
        C.euclideanDual = ⊥ ∧
        C₁ = cyclicCodeOfGenPoly 18 (Polynomial.X ^ 9 - 1) ∧
        IsPermutationEquivalent (plotkinCode C C.euclideanDual) C₁ ∧
        (¬ ∃ φ : Multiplicative (ZMod 9) × Multiplicative (ZMod 9) →*
          permutationAut (plotkinCode C C.euclideanDual), Function.Injective φ) ∧
        (¬ ∃ φ : Multiplicative (ZMod 9) × Multiplicative (ZMod 9) →* permutationAut C₁,
          Function.Injective φ) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  obtain ⟨α, hα⟩ := exists_isPrimitiveRoot_9_galoisField
  have hδ : ((2 ^ 2) ^ ((3 + 1) / 2) - 2 ^ 2) / 7 = 1 := by decide
  have hT_empty : bchDefiningSet 9 (Fintype.card (GaloisField 2 2)) 1 = ∅ := by
    ext x
    simp [mem_bchDefiningSet_iff]
  have hg₁_one : genPolyOfDefiningSet (GaloisField 2 2) α
      (bchDefiningSet 9 (Fintype.card (GaloisField 2 2)) 1) = 1 := by
    rw [hT_empty, genPolyOfDefiningSet_def]
    exact Finset.prod_eq_one fun C hC ↦ absurd C.2 (by simp)
  dsimp only
  refine ⟨α, hα, ?_⟩
  rw [hδ, hg₁_one, cyclicCodeOfGenPoly_one, Submodule.euclideanDual_top_eq_bot, one_pow, one_mul]
  have hv := vanLint_isPermutationEquivalent (F := GaloisField 2 2) (n := 9) (by decide)
    (g₁ := 1) (g₂ := Polynomial.X ^ 9 - 1) (by simp)
  rw [one_pow, one_mul, cyclicCodeOfGenPoly_one, cyclicCodeOfGenPoly_X_pow_sub_one] at hv
  refine ⟨rfl, rfl, rfl, rfl, hv, ?_, ?_⟩
  · rintro ⟨φ, hφ⟩
    exact no_injective_zmod_nine_prod_plotkinAut_nine (GaloisField 2 2) φ hφ
  · rintro ⟨φ, hφ⟩
    exact no_injective_zmod_nine_prod_cyclicCode_eighteen (GaloisField 2 2) φ hφ

/-- **Section 4 automorphism erratum for Theorem 4.2**
(`main.tex:156`):
at $s = 1, m = 3, \mu = 7$ ($n_0 = 9, n = 18$) over $\mathbb{F}_4 = \mathrm{GaloisField}\,2\,2$,
the BCH parameters give $\delta = (2^3 - 1)/7 = 1$, ${\bf T} = \emptyset$, ${\bf C} = \top$,
${\bf C}^{\perp_H} = \bot$, and ${\bf C}_1 = {\bf C}_{X^9 - 1} \subseteq \mathbb{F}_4^{18}$.
Neither `plotkinCode C (C.hermitianDual 2 hq)` nor ${\bf C}_1$ admits an injective group
homomorphism from $\mathbb{Z}_{n/2} \times \mathbb{Z}_{n/2} = \mathbb{Z}_9 \times \mathbb{Z}_9$
into its permutation automorphism group. -/
theorem theorem_4_2_erratum_n_eighteen :
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    let _ : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
    have hq : Nat.card (GaloisField 2 2) = 2 ^ 2 := by
      rw [GaloisField.card 2 2 (by decide)]
    ∃ α : (Polynomial.X ^ 9 - 1 : (GaloisField 2 2)[X]).SplittingField,
      IsPrimitiveRoot α 9 ∧
      let δ := (2 ^ 3 - 1) / 7
      let T := bchDefiningSet 9 (2 ^ 2) δ
      let g₁ := genPolyOfDefiningSet (GaloisField 2 2) α T
      let C := cyclicCodeOfGenPoly 9 g₁
      let C₁ := cyclicCodeOfGenPoly 18 (g₁ ^ 2 * (Polynomial.X ^ 9 - 1))
      δ = 1 ∧
        C = ⊤ ∧
        C.hermitianDual 2 hq = ⊥ ∧
        C₁ = cyclicCodeOfGenPoly 18 (Polynomial.X ^ 9 - 1) ∧
        IsPermutationEquivalent (plotkinCode C (C.hermitianDual 2 hq)) C₁ ∧
        (¬ ∃ φ : Multiplicative (ZMod 9) × Multiplicative (ZMod 9) →*
          permutationAut (plotkinCode C (C.hermitianDual 2 hq)), Function.Injective φ) ∧
        (¬ ∃ φ : Multiplicative (ZMod 9) × Multiplicative (ZMod 9) →* permutationAut C₁,
          Function.Injective φ) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  have hq : Nat.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [GaloisField.card 2 2 (by decide)]
  obtain ⟨α, hα⟩ := exists_isPrimitiveRoot_9_galoisField
  have hδ : (2 ^ 3 - 1) / 7 = 1 := by decide
  have hT_empty : bchDefiningSet 9 (2 ^ 2) 1 = ∅ := by
    ext x
    simp [mem_bchDefiningSet_iff]
  have hg₁_one : genPolyOfDefiningSet (GaloisField 2 2) α (bchDefiningSet 9 (2 ^ 2) 1) = 1 := by
    rw [hT_empty, genPolyOfDefiningSet_def]
    exact Finset.prod_eq_one fun C hC ↦ absurd C.2 (by simp)
  dsimp only
  refine ⟨α, hα, ?_⟩
  rw [hδ, hg₁_one, cyclicCodeOfGenPoly_one, Submodule.hermitianDual_top hq, one_pow, one_mul]
  have hv := vanLint_isPermutationEquivalent (F := GaloisField 2 2) (n := 9) (by decide)
    (g₁ := 1) (g₂ := Polynomial.X ^ 9 - 1) (by simp)
  rw [one_pow, one_mul, cyclicCodeOfGenPoly_one, cyclicCodeOfGenPoly_X_pow_sub_one] at hv
  refine ⟨rfl, rfl, rfl, rfl, hv, ?_, ?_⟩
  · rintro ⟨φ, hφ⟩
    exact no_injective_zmod_nine_prod_plotkinAut_nine (GaloisField 2 2) φ hφ
  · rintro ⟨φ, hφ⟩
    exact no_injective_zmod_nine_prod_cyclicCode_eighteen (GaloisField 2 2) φ hφ

private lemma mul_twenty_one_not_mem_bchDefiningSet_63 (a : ℕ) (ha : (a : ZMod 21) = 0)
    {δ : ℕ} (hδ : δ ≤ 12) :
    (a : ZMod 63) ∉ bchDefiningSet 63 4 δ := by
  intro hmem
  rcases mem_bchDefiningSet_iff.mp hmem with ⟨i, hi, hxi⟩
  rw [Finset.mem_Ico] at hi
  rcases ZMod.mem_cyclotomicCoset.mp hxi with ⟨k, hk⟩
  have hcast := congrArg (ZMod.castHom (by decide : 21 ∣ 63) (ZMod 21)) hk
  simp only [map_mul, map_pow, map_natCast] at hcast
  rw [ha] at hcast
  have hu : IsUnit ((4 : ZMod 21) ^ k) :=
    ((ZMod.isUnit_iff_coprime 4 21).mpr (by decide)).pow k
  have hi0 : (i : ZMod 21) = 0 := hu.mul_left_eq_zero.mp hcast.symm
  have hdvd21 : 21 ∣ i := (ZMod.natCast_eq_zero_iff i 21).mp hi0
  have := Nat.le_of_dvd hi.1 hdvd21
  omega

private lemma bchDefiningSet_63_card_lt {δ : ℕ} (hδ : δ ≤ 12) :
    (bchDefiningSet 63 4 δ).card < 63 := by
  have hss : bchDefiningSet 63 4 δ ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦
      mul_twenty_one_not_mem_bchDefiningSet_63 21 (by decide) hδ
        (heq ▸ Finset.mem_univ (21 : ZMod 63))⟩
  simpa [ZMod.card] using Finset.card_lt_card hss

/-- **Corollary 4.1 left-block shift counterexample at $q = 4, m = 3, \mu = 1$**
($n_0 = 63, n = 126, \delta = 12$ over $\mathbb{F}_4$): the residue $j = 21$ satisfies
$21 \notin {\bf T}$ and $-21 = 42 \notin {\bf T}$ (hence $21 \in ({\bf T}^c)^{-1}$), so
`leftBlockShiftPerm 63` does not lie in `permutationAut (plotkinCode C C.euclideanDual)`. -/
theorem leftBlockShiftPerm_not_mem_cor_4_1_63
    {E : Type*} [Field E] [Algebra (GaloisField 2 2) E] [Algebra.IsAlgebraic (GaloisField 2 2) E]
    {α : E} (hα : IsPrimitiveRoot α 63) :
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    let T := bchDefiningSet 63 4 12
    let C := cyclicCodeOfGenPoly 63 (genPolyOfDefiningSet (GaloisField 2 2) α T)
    LinearEquiv.funCongrLeft (GaloisField 2 2) (GaloisField 2 2) (leftBlockShiftPerm 63).symm ∉
      permutationAut (plotkinCode C C.euclideanDual) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  have hcop : (Fintype.card (GaloisField 2 2)).Coprime 63 := by rw [hcard]; decide
  have hT : IsCyclotomicClosed 63 (Fintype.card (GaloisField 2 2)) (bchDefiningSet 63 4 12) := by
    rw [hcard]
    exact isCyclotomicClosed_bchDefiningSet (by decide) 12
  have hT_dual : IsCyclotomicClosed 63 (Fintype.card (GaloisField 2 2))
      (negDefiningSet 63 (bchDefiningSet 63 4 12)ᶜ) :=
    (hT.compl hcop).negDefiningSet
  have hlt : (bchDefiningSet 63 4 12).card < 63 := bchDefiningSet_63_card_lt le_rfl
  have h21_0 : (21 : ZMod 63) ≠ 0 := by decide
  have h21_nmem : (21 : ZMod 63) ∉ bchDefiningSet 63 4 12 :=
    mul_twenty_one_not_mem_bchDefiningSet_63 21 (by decide) le_rfl
  have h21_neg : (21 : ZMod 63) ∈ negDefiningSet 63 (bchDefiningSet 63 4 12)ᶜ := by
    rw [mem_negDefiningSet_iff, Finset.mem_compl]
    have hneg21 : -(21 : ZMod 63) = 42 := by decide
    rw [hneg21]
    exact mul_twenty_one_not_mem_bchDefiningSet_63 42 (by decide) le_rfl
  have hdual :=
    euclideanDual_cyclicCodeOfGenPoly_genPolyOfDefiningSet (GaloisField 2 2) hcop hα hT
  dsimp only
  rw [hdual]
  exact leftBlockShiftPerm_not_mem_permutationAut_of_not_mem (GaloisField 2 2) hcop hα hT hT_dual
    hlt h21_0 h21_nmem h21_neg

/-- **Corollary 4.2 left-block shift counterexample at $q = 2, m = 3, \mu = 1$**
($n_0 = 63, n = 126, \delta = 7$ over $\mathbb{F}_4$): the residue $j = 21$ satisfies
$21 \notin {\bf T}$ and $-2 \cdot 21 \equiv 21 \pmod{63}$ (hence
$21 \in ({\bf T}^c)^{-2}$), so `leftBlockShiftPerm 63` does not lie in
`permutationAut (plotkinCode C (C.hermitianDual 2 hq))`. -/
theorem leftBlockShiftPerm_not_mem_cor_4_2_63
    {E : Type*} [Field E] [Algebra (GaloisField 2 2) E] [Algebra.IsAlgebraic (GaloisField 2 2) E]
    {α : E} (hα : IsPrimitiveRoot α 63) :
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
    have hq : Nat.card (GaloisField 2 2) = 2 ^ 2 := by
      rw [GaloisField.card 2 2 (by decide)]
    let T := bchDefiningSet 63 4 7
    let C := cyclicCodeOfGenPoly 63 (genPolyOfDefiningSet (GaloisField 2 2) α T)
    LinearEquiv.funCongrLeft (GaloisField 2 2) (GaloisField 2 2) (leftBlockShiftPerm 63).symm ∉
      permutationAut (plotkinCode C (C.hermitianDual 2 hq)) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hq : Nat.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [GaloisField.card 2 2 (by decide)]
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  have hcop : (Fintype.card (GaloisField 2 2)).Coprime 63 := by rw [hcard]; decide
  have hT : IsCyclotomicClosed 63 (Fintype.card (GaloisField 2 2)) (bchDefiningSet 63 4 7) := by
    rw [hcard]
    exact isCyclotomicClosed_bchDefiningSet (by decide) 7
  have hT_dual : IsCyclotomicClosed 63 (Fintype.card (GaloisField 2 2))
      (negMulDefiningSet 63 2 (bchDefiningSet 63 4 7)ᶜ) :=
    (hT.compl hcop).negMulDefiningSet 2
  have hlt : (bchDefiningSet 63 4 7).card < 63 := bchDefiningSet_63_card_lt (by decide)
  have h21_0 : (21 : ZMod 63) ≠ 0 := by decide
  have h21_nmem : (21 : ZMod 63) ∉ bchDefiningSet 63 4 7 :=
    mul_twenty_one_not_mem_bchDefiningSet_63 21 (by decide) (by decide)
  have h21_neg : (21 : ZMod 63) ∈ negMulDefiningSet 63 2 (bchDefiningSet 63 4 7)ᶜ := by
    rw [mem_negMulDefiningSet_iff]
    refine ⟨21, Finset.mem_compl.mpr h21_nmem, ?_⟩
    decide
  have hq1 : Nat.card (GaloisField 2 2) = (2 ^ 1) ^ 2 := by simpa using hq
  have hdual :
      (cyclicCodeOfGenPoly 63 (genPolyOfDefiningSet (GaloisField 2 2) α (bchDefiningSet 63 4 7))
          ).hermitianDual 2 hq =
        cyclicCodeOfGenPoly 63
          (genPolyOfDefiningSet (GaloisField 2 2) α
            (negMulDefiningSet 63 2 (bchDefiningSet 63 4 7)ᶜ)) := by
    simpa [pow_one] using
      hermitianDual_cyclicCodeOfGenPoly_genPolyOfDefiningSet (GaloisField 2 2) (s := 1)
        hq1 (by decide : ((2 ^ 1) ^ 2).Coprime 63) hα (by simpa [hcard] using hT)
  dsimp only
  rw [hdual]
  exact leftBlockShiftPerm_not_mem_permutationAut_of_not_mem (GaloisField 2 2) hcop hα hT hT_dual
    hlt h21_0 h21_nmem h21_neg

end Section4Counterexamples

end Papers.arxiv_2306_14342
