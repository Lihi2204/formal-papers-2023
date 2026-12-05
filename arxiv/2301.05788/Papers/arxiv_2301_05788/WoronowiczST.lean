module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyeok Kye, "Exposedness of elementary
   positive maps between matrix algebras", arXiv:2301.05788 (v1),
   https://arxiv.org/abs/2301.05788. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2301_05788.Woronowicz

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Direct Woronowicz Proofs for the Embedding Map `S` and Compression Map `T`

This module formalizes the remainder of Section 4 (L696–738) of Kye (`arXiv:2301.05788v1`):
* Failure of Theorem 4.1's unitality and irreducibility hypotheses for `S : M_r → M_n` (`r < n`),
* Direct Woronowicz proof that `ker Ŝ = N_S` and that `S` is exposed for all `r ≤ n` without
  Proposition 2.1,
* Dimension computations `dim V_i^T = m(2m - 1)`, `dim N_T = m^2 r - m` (`2 ≤ r ≤ m`),
  `dim ker T̂ = m^2 r - r`, and the strict inclusion `N_T < ker T̂` for `1 ≤ r < m`,
* Direct Woronowicz proof that `T : M_m → M_r` is exposed for all `r ≤ m` without
  Proposition 2.1, using the orthogonal defect vectors `|ζ_k⟩` (`r ≤ k < m`).
-/

namespace Papers.arxiv_2301_05788

open scoped Matrix ComplexOrder TensorProduct InnerProductSpace

noncomputable section

public section

/-! ### Failure of Theorem 4.1 Hypotheses for `S` -/

/-- When `r < n`, the upper-left embedding `S : M_r → M_n` is not unital (Section 4, L696–697). -/
theorem not_isUnitalMap_embedMap {r n : ℕ} (h : r < n) : ¬ IsUnitalMap (embedMap h.le) := by
  rw [isUnitalMap_def]
  intro hun
  have hrr := congr_fun (congr_fun hun ⟨r, h⟩) ⟨r, h⟩
  simp [embedMap_apply] at hrr

/-- When `1 ≤ r < n`, the upper-left embedding `S : M_r → M_n` is not irreducible (Section 4,
L696–697). -/
theorem not_isIrreducibleMap_embedMap {r n : ℕ} (hr : 1 ≤ r) (h : r < n) :
    ¬ IsIrreducibleMap (embedMap h.le) := by
  rw [isIrreducibleMap_def]
  intro hirr
  let kr : Fin n := ⟨r, h⟩
  let X : Matrix (Fin n) (Fin n) ℂ := Matrix.single kr kr (1 : ℂ)
  have hcomm : ∀ a : Matrix (Fin r) (Fin r) ℂ, X * embedMap h.le a = embedMap h.le a * X := by
    intro a
    ext i j
    simp only [X, Matrix.mul_apply, Matrix.single, Matrix.of_apply, embedMap_apply]
    have hL : ∑ x : Fin n,
        (if kr = i ∧ kr = x then (1 : ℂ) else 0) *
          (if hx : x.1 < r then if hj : j.1 < r then a ⟨x.1, hx⟩ ⟨j.1, hj⟩ else 0 else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        by_cases hkx : kr = x
        · subst hkx; simp [kr]
        · simp [hkx]
    have hR : ∑ x : Fin n,
        (if hi : i.1 < r then if hx : x.1 < r then a ⟨i.1, hi⟩ ⟨x.1, hx⟩ else 0 else 0) *
          (if kr = x ∧ kr = j then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        by_cases hkx : kr = x
        · subst hkx; simp [kr]
        · simp [hkx]
    rw [hL, hR]
  obtain ⟨c, hc⟩ := hirr X hcomm
  let z0 : Fin n := ⟨0, lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) h.le⟩
  have h0 := congr_fun (congr_fun hc z0) z0
  have hr' := congr_fun (congr_fun hc kr) kr
  have hne : kr ≠ z0 := fun he ↦ by have := congr_arg Fin.val he; simp [kr, z0] at this; omega
  simp only [X, Matrix.single, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_one, ↓reduceIte, hne, false_and] at h0 hr'
  rw [← h0] at hr'
  exact one_ne_zero hr'

/-! ### Shared Helpers -/

private lemma sum_fin_castLE {r n : ℕ} (h : r ≤ n) {f : Fin n → ℂ}
    (hf : ∀ k : Fin n, ¬ k.1 < r → f k = 0) :
    ∑ k : Fin n, f k = ∑ k : Fin r, f (Fin.castLE h k) := by
  rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE h)) (Finset.subset_univ _)]
  · exact Finset.sum_image (fun _ _ _ _ heq ↦ Fin.castLE_injective h heq)
  · intro k _ hk
    apply hf k
    intro hlt
    exact hk (Finset.mem_image.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

private lemma finrank_span_pairwise_orthogonal' {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : ι → E) (hne : ∀ a, v a ≠ 0) (horth : ∀ a b, a ≠ b → inner ℂ (v a) (v b) = 0) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = Fintype.card ι :=
  finrank_span_eq_card (linearIndependent_of_ne_zero_of_inner_eq_zero hne horth)

private lemma woroVi_orthogonal_coords_of_mem {r : ℕ} (hr : 2 ≤ r) {i : Fin r} (hi : i.1 ≠ 0)
    {v : EuclideanSpace ℂ (Fin r × Fin r × Fin r)} (hv : v ∈ (woroVi i)ᗮ) :
    (∀ x : Fin r, v (x, ⟨0, by omega⟩, ⟨0, by omega⟩) = v (x, i, i)) ∧
    (∀ x y : Fin r, y.1 ≠ 0 → v (x, y, ⟨0, by omega⟩) = 0) ∧
    (∀ x y : Fin r, y ≠ i → v (x, y, i) = 0) := by
  let z0 : Fin r := ⟨0, by omega⟩
  have hz0_ne : z0 ≠ i := fun h ↦ hi (congr_arg Fin.val h).symm
  rw [woroVi_orthogonal_eq hr hi] at hv
  let P : Submodule ℂ (EuclideanSpace ℂ (Fin r × Fin r × Fin r)) :=
    { carrier := {w | (∀ x : Fin r, w (x, z0, z0) = w (x, i, i)) ∧
          (∀ x y : Fin r, y.1 ≠ 0 → w (x, y, z0) = 0) ∧
          (∀ x y : Fin r, y ≠ i → w (x, y, i) = 0)}
      add_mem' := fun {a b} ha hb ↦
        ⟨fun x ↦ by simp [ha.1 x, hb.1 x],
         fun x y hy ↦ by simp [ha.2.1 x y hy, hb.2.1 x y hy],
         fun x y hy ↦ by simp [ha.2.2 x y hy, hb.2.2 x y hy]⟩
      zero_mem' := ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
      smul_mem' := fun c {a} ha ↦
        ⟨fun x ↦ by simp [ha.1 x],
         fun x y hy ↦ by simp [ha.2.1 x y hy],
         fun x y hy ↦ by simp [ha.2.2 x y hy]⟩ }
  have hle : Submodule.span ℂ
      ({w | ∃ j : Fin r,
          w = EuclideanSpace.single (j, z0, z0) (1 : ℂ) +
              EuclideanSpace.single (j, i, i) (1 : ℂ)} ∪
       {w | ∃ (x y z : Fin r), z.1 ≠ 0 ∧ z ≠ i ∧
          w = EuclideanSpace.single (x, y, z) (1 : ℂ)}) ≤ P := by
    rw [Submodule.span_le]
    rintro w (⟨j, rfl⟩ | ⟨x, y, z, hz0, hzi, rfl⟩)
    · refine ⟨fun a ↦ ?_, fun a b hb ↦ ?_, fun a b hb ↦ ?_⟩
      · simp [hz0_ne, hz0_ne.symm]
      · have hbz : b ≠ z0 := fun h ↦ hb (congr_arg Fin.val h)
        simp [hbz, hz0_ne]
      · simp [hz0_ne.symm, hb]
    · have hzz0 : z ≠ z0 := fun h ↦ hz0 (congr_arg Fin.val h)
      refine ⟨fun a ↦ ?_, fun a b _ ↦ ?_, fun a b _ ↦ ?_⟩
      · simp [hzz0.symm, Ne.symm hzi]
      · simp [hzz0.symm]
      · simp [Ne.symm hzi]
  exact hle hv

private lemma woroXi_bilinear_eq_zero_imp {r : ℕ} (c : Fin r → Fin r → ℂ)
    (h : ∀ α : Fin r → ℂ, ∑ x : Fin r, ∑ y : Fin r,
      star (woroXi r α x) * woroXi r α y * c x y = 0) :
    ∀ x y : Fin r, c x y = 0 := by
  let degH : Fin r → (Fin r → ℕ) := fun y ↦ if y.1 = 0 then 0 else Pi.single y 1
  let mon : Fin r × Fin r → (Fin r → ℕ) × (Fin r → ℕ) := fun p ↦ (degH p.2, degH p.1)
  have hdegH_inj : Function.Injective degH := by
    intro a b hab
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · exact Fin.ext (ha.trans hb.symm)
    · have := congr_fun hab b; simp [degH, ha, hb] at this
    · have := congr_fun hab a; simp [degH, ha, hb] at this
    · have := congr_fun hab a
      simp only [degH, ha, hb, ↓reduceIte, Pi.single_apply] at this
      by_contra hne; simp [hne] at this
  have hmon_inj : Function.Injective mon := fun p₁ p₂ heq ↦
    Prod.ext (hdegH_inj (congr_arg Prod.snd heq)) (hdegH_inj (congr_arg Prod.fst heq))
  have hprod_degH : ∀ (α : Fin r → ℂ) (y : Fin r), ∏ k : Fin r, α k ^ degH y k = woroXi r α y := by
    intro α y
    by_cases hy : y.1 = 0
    · simp [degH, hy, woroXi_apply]
    · simp only [degH, hy, ↓reduceIte, woroXi_apply]
      rw [Finset.prod_eq_single y]
      · simp
      · intro k _ hk; simp [hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  let coeff : (Fin r → ℕ) × (Fin r → ℕ) → ℂ := fun q ↦
    ∑ p : Fin r × Fin r, if mon p = q then c p.1 p.2 else 0
  have hcoeff_mon : ∀ p : Fin r × Fin r, coeff (mon p) = c p.1 p.2 := fun p ↦ by
    simp only [coeff]
    rw [Finset.sum_eq_single p]
    · simp
    · intro p' _ hp'
      have hne : mon p' ≠ mon p := fun heq ↦ hp' (hmon_inj heq)
      simp [hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hlin : ∀ α : Fin r → ℂ,
      ∑ q ∈ Finset.univ.image mon, coeff q *
        (∏ k : Fin r, α k ^ q.1 k * star (α k) ^ q.2 k) = 0 := by
    intro α
    rw [Finset.sum_image (fun _ _ _ _ heq ↦ hmon_inj heq), Fintype.sum_prod_type]
    rw [← h α]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hcoeff_mon (x, y), Finset.prod_mul_distrib]
    have hst : ∏ k : Fin r, star (α k) ^ degH x k = star (woroXi r α x) := by
      simpa [star_prod] using congr_arg star (hprod_degH α x)
    dsimp only [mon]
    rw [hprod_degH, hst]
    ring
  intro x y
  have h0 := complex_monomial_linearIndependent (Finset.univ.image mon) coeff hlin (mon (x, y))
    (Finset.mem_image_of_mem mon (Finset.mem_univ (x, y)))
  rwa [hcoeff_mon (x, y)] at h0

/-! ### Direct Woronowicz Proof for `S : M_r → M_n` (`r ≤ n`) -/

/-- Extended vector `|η_i^S⟩ = (ᾱ_i, 0, ..., -1, ..., 0, β_{r+1}, ..., β_n)ᵀ ∈ ℂ^n`
(Section 4, L705). -/
def woroEtaS {r n : ℕ} (_h : r ≤ n) (i : Fin r) (α : Fin r → ℂ) (β : Fin n → ℂ) : Fin n → ℂ :=
  fun k ↦ if hk : k.1 < r then woroEta i α ⟨k.1, hk⟩ else β k

@[simp]
lemma woroEtaS_apply {r n : ℕ} (h : r ≤ n) (i : Fin r) (α : Fin r → ℂ) (β : Fin n → ℂ)
    (k : Fin n) :
    woroEtaS h i α β k = if hk : k.1 < r then woroEta i α ⟨k.1, hk⟩ else β k := by
  rfl

/-- Subspace `V_i^S = span{|ξ⟩ ⊗ |ξ̄⟩ ⊗ |η_i^S⟩} ⊂ ℂ^r ⊗ ℂ^r ⊗ ℂ^n` (Section 4, L706–707). -/
def woroViS {r n : ℕ} (h : r ≤ n) (i : Fin r) :
    Submodule ℂ (EuclideanSpace ℂ (Fin r × Fin r × Fin n)) :=
  Submodule.span ℂ
    {v | ∃ (α : Fin r → ℂ) (β : Fin n → ℂ),
      v = tensorCoordEquiv r n (vecProj (woroXi r α) ⊗ₜ[ℂ] woroEtaS h i α β)}

private def zetaVecS {r n : ℕ} (h : r ≤ n) (j : Fin r) :
    EuclideanSpace ℂ (Fin r × Fin r × Fin n) :=
  ∑ k : Fin r, EuclideanSpace.single (j, k, Fin.castLE h k) (1 : ℂ)

private def embedSpace {r n : ℕ} (_h : r ≤ n) :
    EuclideanSpace ℂ (Fin r × Fin r × Fin r) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin r × Fin r × Fin n) where
  toFun u := WithLp.toLp 2 fun p ↦ if hz : p.2.2.1 < r then u (p.1, p.2.1, ⟨p.2.2.1, hz⟩) else 0
  map_add' u₁ u₂ := by ext ⟨x, y, z⟩; dsimp; split_ifs <;> simp
  map_smul' c u := by ext ⟨x, y, z⟩; dsimp; split_ifs <;> simp

private lemma embedSpace_injective {r n : ℕ} (h : r ≤ n) :
    Function.Injective (embedSpace h) := by
  intro u₁ u₂ heq
  ext ⟨x, y, z⟩
  have hxyz := congr_fun (congr_arg WithLp.ofLp heq) (x, y, Fin.castLE h z)
  simpa [embedSpace, z.2] using hxyz

private lemma embedSpace_zetaVec {r n : ℕ} (h : r ≤ n) (j : Fin r) :
    embedSpace h (zetaVec r j) = zetaVecS h j := by
  ext ⟨x, y, z⟩
  simp only [embedSpace, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, zetaVec_def, zetaVecS,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply, Prod.mk.injEq]
  by_cases hzr : z.1 < r
  · simp only [hzr, ↓reduceDIte]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hiff : (⟨z.1, hzr⟩ : Fin r) = k ↔ z = Fin.castLE h k := by
      simp [Fin.ext_iff]
    simp [hiff]
  · simp only [hzr, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : z ≠ Fin.castLE h k := fun heq ↦ hzr (by rw [heq]; exact k.2)
    simp [hne]

private lemma woroViS_le_map_woronowiczSubspace {r n : ℕ} (h : r ≤ n) {i : Fin r} (hi : i.1 ≠ 0) :
    woroViS h i ≤
      (woronowiczSubspace (embedMap h)).map (tensorCoordEquiv r n).toLinearMap := by
  rw [woroViS, Submodule.span_le]
  rintro v ⟨α, β, rfl⟩
  refine ⟨vecProj (woroXi r α) ⊗ₜ[ℂ] woroEtaS h i α β, ?_, rfl⟩
  rw [woronowiczSubspace_def]
  refine Submodule.subset_span
    ⟨vecProj (woroXi r α), woroEtaS h i α β, vecProj_posSemidef _, ?_, rfl⟩
  ext x
  simp only [Matrix.mulVec, dotProduct, embedMap_apply, Pi.zero_apply]
  by_cases hx : x.1 < r
  · simp only [hx, ↓reduceDIte]
    rw [sum_fin_castLE h (fun k hk ↦ by simp [hk])]
    let z0 : Fin r := ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.2⟩
    have hne : z0 ≠ i := fun heq ↦ hi (congr_arg Fin.val heq).symm
    calc ∑ y : Fin r,
            (if hy : (Fin.castLE h y).1 < r then
                vecProj (woroXi r α) ⟨x.1, hx⟩ ⟨(Fin.castLE h y).1, hy⟩
              else 0) * woroEtaS h i α β (Fin.castLE h y)
        = ∑ y : Fin r, woroXi r α ⟨x.1, hx⟩ * star (woroXi r α y) * woroEta i α y :=
          Finset.sum_congr rfl fun y _ ↦ by simp [y.2, vecProj_apply, woroEtaS_apply]
      _ = woroXi r α ⟨x.1, hx⟩ * star (woroXi r α z0) * woroEta i α z0 +
          woroXi r α ⟨x.1, hx⟩ * star (woroXi r α i) * woroEta i α i := by
          rw [← Finset.sum_subset (s₁ := {z0, i}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hne]
          · intro y _ hy
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
            have hy0 : y.1 ≠ 0 := fun h0 ↦ hy.1 (Fin.ext h0)
            simp [woroEta_apply, hy0, hy.2]
      _ = 0 := by simp [woroXi_apply, woroEta_apply, z0, hi]
  · simp [hx]

private lemma woroViS_orthogonal_eq_map {r n : ℕ} (h : r ≤ n) {i : Fin r} :
    (woroViS h i)ᗮ = ((woroVi i)ᗮ).map (embedSpace h) := by
  let res : EuclideanSpace ℂ (Fin r × Fin r × Fin n) → EuclideanSpace ℂ (Fin r × Fin r × Fin r) :=
    fun v ↦ WithLp.toLp 2 fun p ↦ v (p.1, p.2.1, Fin.castLE h p.2.2)
  have hsplit : ∀ (v : EuclideanSpace ℂ (Fin r × Fin r × Fin n)) (α : Fin r → ℂ) (β : Fin n → ℂ),
      inner ℂ (tensorCoordEquiv r n (vecProj (woroXi r α) ⊗ₜ[ℂ] woroEtaS h i α β)) v =
        inner ℂ (tensorCoordEquiv r r (vecProj (woroXi r α) ⊗ₜ[ℂ] woroEta i α)) (res v) +
        ∑ z ∈ Finset.univ.filter (fun z : Fin n ↦ r ≤ z.1),
          star (β z) * ∑ x : Fin r, ∑ y : Fin r,
            star (woroXi r α x) * woroXi r α y * v (x, y, z) := by
    intro v α β
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [Fintype.sum_prod_type, tensorCoordEquiv_vecProj_tmul_apply, RCLike.inner_apply,
      woroEtaS_apply, res]
    have hswap : ∀ f : Fin r → Fin r → Fin n → ℂ,
        ∑ x : Fin r, ∑ y : Fin r, ∑ z : Fin n, f x y z =
          ∑ z : Fin n, ∑ x : Fin r, ∑ y : Fin r, f x y z := by
      intro f
      conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    have hswapR : ∀ f : Fin r → Fin r → Fin r → ℂ,
        ∑ x : Fin r, ∑ y : Fin r, ∑ z : Fin r, f x y z =
          ∑ z : Fin r, ∑ x : Fin r, ∑ y : Fin r, f x y z := by
      intro f
      conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hswap, hswapR]
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun z : Fin n ↦ z.1 < r)
      (fun z ↦ ∑ x : Fin r, ∑ y : Fin r,
        v (x, y, z) * (starRingEnd ℂ)
          (woroXi r α x * star (woroXi r α y) *
            if hz : z.1 < r then woroEta i α ⟨z.1, hz⟩ else β z))).symm
    rw [hpart]
    congr 1
    · refine Finset.sum_bij (fun z hz ↦ (⟨z.1, (Finset.mem_filter.mp hz).2⟩ : Fin r))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ hab ↦ by rw [Fin.ext_iff] at hab ⊢; exact hab)
        (fun z _ ↦ ⟨Fin.castLE h z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩, Fin.ext rfl⟩)
        (fun z hz ↦ ?_)
      have hzr : z.1 < r := (Finset.mem_filter.mp hz).2
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      have hcast : Fin.castLE h ⟨z.1, hzr⟩ = z := Fin.ext rfl
      rw [hcast]
      simp [hzr]
    · have hfilt : Finset.univ.filter (fun z : Fin n ↦ ¬ z.1 < r) =
          Finset.univ.filter (fun z : Fin n ↦ r ≤ z.1) := by ext z; simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hnot : ¬ z.1 < r := Nat.not_lt.mpr (Finset.mem_filter.mp hz).2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [hnot, ↓reduceDIte, map_mul, ← Complex.star_def, star_star]
      ring
  ext v
  constructor
  · intro hv
    have hv_gen : ∀ (α : Fin r → ℂ) (β : Fin n → ℂ),
        inner ℂ (tensorCoordEquiv r n (vecProj (woroXi r α) ⊗ₜ[ℂ] woroEtaS h i α β)) v = 0 :=
      fun α β ↦ (Submodule.mem_orthogonal _ _).mp hv _ (Submodule.subset_span ⟨α, β, rfl⟩)
    have hres : res v ∈ (woroVi i)ᗮ := by
      rw [woroVi_def, Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
        rw [inner_add_left, hx, hy, add_zero]) (fun c _ _ hx ↦ by
        rw [inner_smul_left, hx, mul_zero]) hu
      rintro _ ⟨α, rfl⟩
      have h0 := hv_gen α 0
      rw [hsplit v α 0] at h0
      simpa using h0
    have hzero : ∀ (x y : Fin r) (z : Fin n), r ≤ z.1 → v (x, y, z) = 0 := by
      intro x y z hz
      have hbil : ∀ α : Fin r → ℂ,
          ∑ a : Fin r, ∑ b : Fin r, star (woroXi r α a) * woroXi r α b * v (a, b, z) = 0 := by
        intro α
        have h0 := hv_gen α 0
        have h1 := hv_gen α (Pi.single z (1 : ℂ))
        rw [hsplit v α 0] at h0
        rw [hsplit v α (Pi.single z (1 : ℂ))] at h1
        simp only [Pi.zero_apply, star_zero, zero_mul, Finset.sum_const_zero, add_zero] at h0
        rw [h0, zero_add] at h1
        rw [Finset.sum_eq_single z] at h1
        · simpa using h1
        · intro w _ hw; simp [hw]
        · intro hm; exact (hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)).elim
      exact woroXi_bilinear_eq_zero_imp (fun a b ↦ v (a, b, z)) hbil x y
    refine ⟨res v, hres, ?_⟩
    ext ⟨x, y, z⟩
    simp only [embedSpace, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, res]
    by_cases hzr : z.1 < r
    · have hcast : Fin.castLE h ⟨z.1, hzr⟩ = z := Fin.ext rfl
      simp [hzr, hcast]
    · simp only [hzr, ↓reduceDIte]
      exact (hzero x y z (Nat.le_of_not_lt hzr)).symm
  · rintro ⟨u, hu, rfl⟩
    rw [woroViS, Submodule.mem_orthogonal]
    intro w hw
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
      rw [inner_add_left, hx, hy, add_zero]) (fun c _ _ hx ↦ by
      rw [inner_smul_left, hx, mul_zero]) hw
    rintro _ ⟨α, β, rfl⟩
    rw [hsplit (embedSpace h u) α β]
    have hres_eq : res (embedSpace h u) = u := by
      ext ⟨x, y, z⟩; simp [res, embedSpace, z.2]
    rw [hres_eq]
    have h1 : inner ℂ (tensorCoordEquiv r r (vecProj (woroXi r α) ⊗ₜ[ℂ] woroEta i α)) u = 0 := by
      rw [woroVi_def] at hu
      exact (Submodule.mem_orthogonal _ _).mp hu _ (Submodule.subset_span ⟨α, rfl⟩)
    have h2 : ∑ z ∈ Finset.univ.filter (fun z : Fin n ↦ r ≤ z.1),
        star (β z) * ∑ x : Fin r, ∑ y : Fin r,
          star (woroXi r α x) * woroXi r α y * embedSpace h u (x, y, z) = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by
        have hnot : ¬ z.1 < r := Nat.not_lt.mpr (Finset.mem_filter.mp hz).2
        have h0 : ∑ x : Fin r, ∑ y : Fin r,
            star (woroXi r α x) * woroXi r α y * embedSpace h u (x, y, z) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by
            simp [embedSpace, hnot]
        rw [h0, mul_zero]
    rw [h1, h2, add_zero]

/-- Dimension of `V_i^S`: `dim V_i^S = r ((2 + (n - r)) r - 1)` for `2 ≤ r ≤ n` and `i ≠ 0`
(Section 4, L710). -/
theorem finrank_woroViS {r n : ℕ} (hr : 2 ≤ r) (h : r ≤ n) {i : Fin r} (hi : i.1 ≠ 0) :
    Module.finrank ℂ (woroViS h i) = r * ((2 + (n - r)) * r - 1) := by
  have horth_eq : Module.finrank ℂ (woroViS h i)ᗮ = Module.finrank ℂ (woroVi i)ᗮ := by
    rw [woroViS_orthogonal_eq_map]
    exact (Submodule.equivMapOfInjective _ (embedSpace_injective h) _).finrank_eq.symm
  have htot_id := Submodule.finrank_add_finrank_orthogonal (woroVi i)
  have hdim_id : Module.finrank ℂ (EuclideanSpace ℂ (Fin r × Fin r × Fin r)) = r ^ 3 := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]; ring
  rw [finrank_woroVi_id hr hi, hdim_id] at htot_id
  have htot_S := Submodule.finrank_add_finrank_orthogonal (woroViS h i)
  have hdim_S : Module.finrank ℂ (EuclideanSpace ℂ (Fin r × Fin r × Fin n)) = r ^ 2 * n := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    ring
  rw [horth_eq, hdim_S] at htot_S
  have h1 : 1 ≤ 2 * r := by omega
  have h2 : 1 ≤ (2 + (n - r)) * r := by nlinarith
  have h3 : r * (2 * r - 1) ≤ r ^ 3 := by nlinarith
  have h4 : r * ((2 + (n - r)) * r - 1) + (r ^ 3 - r * (2 * r - 1)) = r ^ 2 * n := by
    zify [h1, h2, h3, h]
    ring
  omega

private lemma woronowiczHat_embedMap_apply {r n : ℕ} (h : r ≤ n)
    (t : Matrix (Fin r) (Fin r) ℂ ⊗[ℂ] (Fin n → ℂ)) (j : Fin n) :
    woronowiczHat (embedMap h) t j =
      if hj : j.1 < r then inner ℂ (zetaVecS h ⟨j.1, hj⟩) (tensorCoordEquiv r n t) else 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul a η =>
    rw [woronowiczHat_tmul]
    by_cases hj : j.1 < r
    · simp only [hj, ↓reduceDIte, Matrix.mulVec, dotProduct, embedMap_apply, zetaVecS, sum_inner,
        EuclideanSpace.inner_single_left, tensorCoordEquiv_tmul_apply, map_one, one_mul]
      rw [sum_fin_castLE h (fun k hk ↦ by simp [hk])]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
    · simp only [hj, ↓reduceDIte, Matrix.mulVec, dotProduct, embedMap_apply]
      simp
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy]
    split_ifs
    · rw [inner_add_right]
    · rw [add_zero]

private lemma map_ker_woronowiczHat_embedMap_eq_orthogonal {r n : ℕ} (h : r ≤ n) :
    (LinearMap.ker (woronowiczHat (embedMap h))).map (tensorCoordEquiv r n).toLinearMap =
      (Submodule.span ℂ (Set.range (zetaVecS h)))ᗮ := by
  ext v
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
      rw [inner_add_left, hx, hy, add_zero]) (fun c _ _ hx ↦ by
      rw [inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨j, rfl⟩
    have hj := congr_fun (LinearMap.mem_ker.mp ht) (Fin.castLE h j)
    rw [woronowiczHat_embedMap_apply] at hj
    simpa [j.2] using hj
  · intro hv
    refine ⟨(tensorCoordEquiv r n).symm v, ?_, (tensorCoordEquiv r n).apply_symm_apply v⟩
    change (tensorCoordEquiv r n).symm v ∈ LinearMap.ker (woronowiczHat (embedMap h))
    rw [LinearMap.mem_ker]
    ext j
    rw [woronowiczHat_embedMap_apply, (tensorCoordEquiv r n).apply_symm_apply]
    split_ifs with hj
    · exact (Submodule.mem_orthogonal _ _).mp hv (zetaVecS h ⟨j.1, hj⟩)
        (Submodule.subset_span ⟨⟨j.1, hj⟩, rfl⟩)
    · rfl

private lemma finrank_span_zetaVecS {r n : ℕ} (h : r ≤ n) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (zetaVecS h))) = r := by
  by_cases hr : r = 0
  · subst hr
    have hbot : Submodule.span ℂ (Set.range (zetaVecS h)) = ⊥ := Submodule.eq_bot_of_subsingleton
    rw [hbot, finrank_bot]
  · have hne : ∀ j : Fin r, zetaVecS h j ≠ 0 := by
      intro j heq
      let z0 : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
      have h0 := congr_fun (congr_arg WithLp.ofLp heq) (j, z0, Fin.castLE h z0)
      simp only [zetaVecS, WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply, Prod.mk.injEq,
        PiLp.zero_apply] at h0
      rw [Finset.sum_eq_single z0] at h0
      · simp at h0
      · intro k _ hk; simp [Ne.symm hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have horth : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → inner ℂ (zetaVecS h j₁) (zetaVecS h j₂) = 0 := by
      intro j₁ j₂ hj
      simp only [zetaVecS, inner_sum, sum_inner, EuclideanSpace.inner_single_left,
        PiLp.single_apply, Prod.mk.injEq]
      refine Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦ by simp [hj]
    rw [finrank_span_pairwise_orthogonal' (zetaVecS h) hne horth, Fintype.card_fin]

/-- Dimension of `ker Ŝ`: `dim (ker Ŝ) = r^2 n - r` (Section 4, L711). -/
theorem finrank_ker_woronowiczHat_embedMap {r n : ℕ} (h : r ≤ n) :
    Module.finrank ℂ (LinearMap.ker (woronowiczHat (embedMap h))) = r ^ 2 * n - r := by
  have heq : Module.finrank ℂ (LinearMap.ker (woronowiczHat (embedMap h))) =
      Module.finrank ℂ
        ((LinearMap.ker (woronowiczHat (embedMap h))).map (tensorCoordEquiv r n).toLinearMap) :=
    (Submodule.equivMapOfInjective _ (tensorCoordEquiv r n).injective _).finrank_eq
  rw [heq, map_ker_woronowiczHat_embedMap_eq_orthogonal]
  have htot := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ (Set.range (zetaVecS h)))
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin r × Fin r × Fin n)) = r ^ 2 * n := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    ring
  rw [finrank_span_zetaVecS, hdim] at htot
  omega

/-- Equality `ker Ŝ = N_S` for all `r ≤ n` (Section 4, L711–712). -/
theorem ker_woronowiczHat_embedMap_eq_subspace {r n : ℕ} (h : r ≤ n) :
    LinearMap.ker (woronowiczHat (embedMap h)) = woronowiczSubspace (embedMap h) := by
  symm
  apply le_antisymm (woronowiczSubspace_le_ker_woronowiczHat _)
  by_cases hr2 : 2 ≤ r
  · have horth_le :
        ((woronowiczSubspace (embedMap h)).map (tensorCoordEquiv r n).toLinearMap)ᗮ ≤
          Submodule.span ℂ (Set.range (zetaVecS h)) := by
      intro v hv
      have hmem : ∀ (i : Fin r), i.1 ≠ 0 → v ∈ ((woroVi i)ᗮ).map (embedSpace h) := fun i hi ↦ by
        rw [← woroViS_orthogonal_eq_map]
        exact Submodule.orthogonal_le (woroViS_le_map_woronowiczSubspace h hi) hv
      let i1 : Fin r := ⟨1, by omega⟩
      have hi1 : i1.1 ≠ 0 := by simp [i1]
      obtain ⟨u, _, rfl⟩ := hmem i1 hi1
      have hu_iInf : u ∈ ⨅ (i : Fin r) (_ : i.1 ≠ 0), (woroVi i)ᗮ := by
        rw [Submodule.mem_iInf]
        intro i
        rw [Submodule.mem_iInf]
        intro hi
        obtain ⟨u', hu', heq⟩ := hmem i hi
        rwa [← embedSpace_injective h heq]
      rw [iInf_woroVi_orthogonal_eq hr2] at hu_iInf
      have hmap_span : (Submodule.span ℂ (Set.range (zetaVec r))).map (embedSpace h) =
          Submodule.span ℂ (Set.range (zetaVecS h)) := by
        rw [Submodule.map_span]
        congr 1
        ext w
        simp only [Set.mem_image, Set.mem_range]
        constructor
        · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, (embedSpace_zetaVec h j).symm⟩
        · rintro ⟨j, rfl⟩; exact ⟨zetaVec r j, ⟨j, rfl⟩, embedSpace_zetaVec h j⟩
      rw [← hmap_span]
      exact ⟨u, hu_iInf, rfl⟩
    have hle_map :
        (LinearMap.ker (woronowiczHat (embedMap h))).map (tensorCoordEquiv r n).toLinearMap ≤
          (woronowiczSubspace (embedMap h)).map (tensorCoordEquiv r n).toLinearMap := by
      rw [map_ker_woronowiczHat_embedMap_eq_orthogonal]
      calc (Submodule.span ℂ (Set.range (zetaVecS h)))ᗮ
          ≤ (((woronowiczSubspace (embedMap h)).map (tensorCoordEquiv r n).toLinearMap)ᗮ)ᗮ :=
            Submodule.orthogonal_le horth_le
        _ = (woronowiczSubspace (embedMap h)).map (tensorCoordEquiv r n).toLinearMap :=
            Submodule.orthogonal_orthogonal _
    intro t ht
    rcases hle_map ⟨t, ht, rfl⟩ with ⟨t', ht', heq⟩
    rwa [← (tensorCoordEquiv r n).injective heq]
  · have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with rfl | rfl
    · intro t _
      have ht0 : t = 0 := by
        apply (tensorCoordEquiv 0 n).injective
        ext ⟨x, _, _⟩
        exact Fin.elim0 x
      rw [ht0]
      exact Submodule.zero_mem _
    · intro t ht
      let v := tensorCoordEquiv 1 n t
      have hv0 : v (0, 0, ⟨0, h⟩) = 0 := by
        have hker := congr_fun (LinearMap.mem_ker.mp ht) ⟨0, h⟩
        rw [woronowiczHat_embedMap_apply] at hker
        have h0eq : Fin.castLE h (0 : Fin 1) = ⟨0, h⟩ := Fin.ext rfl
        simpa [zetaVecS, v, EuclideanSpace.inner_single_left, h0eq] using hker
      have ht_eq : t = ∑ z ∈ Finset.univ.filter (fun z : Fin n ↦ z.1 ≠ 0),
          v (0, 0, z) •
            (Matrix.single (0 : Fin 1) (0 : Fin 1) (1 : ℂ) ⊗ₜ[ℂ] Pi.single z (1 : ℂ)) := by
        apply (tensorCoordEquiv 1 n).injective
        ext ⟨x, y, z⟩
        have hx : x = 0 := Fin.eq_zero x
        have hy : y = 0 := Fin.eq_zero y
        subst hx; subst hy
        simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, tensorCoordEquiv_tmul_apply, Matrix.single, Matrix.of_apply,
          Pi.single_apply, and_self, ↓reduceIte, one_mul]
        by_cases hz : z.1 = 0
        · have hz0 : z = ⟨0, h⟩ := Fin.ext hz
          subst hz0
          change v (0, 0, ⟨0, h⟩) = _
          rw [hv0]
          symm
          refine Finset.sum_eq_zero fun w hw ↦ ?_
          have hne : (⟨0, h⟩ : Fin n) ≠ w := fun heq ↦
            (Finset.mem_filter.mp hw).2 (congr_arg Fin.val heq).symm
          simp [hne]
        · rw [Finset.sum_eq_single z]
          · simp [v]
          · intro w _ hw; simp [Ne.symm hw]
          · intro hm; exact (hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)).elim
      rw [ht_eq]
      refine Submodule.sum_mem _ fun z hz ↦ Submodule.smul_mem _ _ ?_
      rw [woronowiczSubspace_def]
      have h1_eq : Matrix.single (0 : Fin 1) (0 : Fin 1) (1 : ℂ) = 1 := by
        ext a b
        have ha : a = 0 := Fin.eq_zero a
        have hb : b = 0 := Fin.eq_zero b
        subst ha; subst hb; simp [Matrix.single]
      refine Submodule.subset_span
        ⟨Matrix.single (0 : Fin 1) (0 : Fin 1) 1, Pi.single z 1,
          h1_eq ▸ Matrix.PosSemidef.one, ?_, rfl⟩
      ext k
      simp only [Matrix.mulVec, dotProduct, embedMap_apply, Pi.single_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hzw : w = z
      · subst hzw
        have hnot : ¬ w.1 < 1 := by have := (Finset.mem_filter.mp hz).2; omega
        simp [hnot]
      · simp [hzw]

/-- Direct Woronowicz proof that `S : M_r → M_n` (`r ≤ n`) is exposed without Proposition 2.1
(Section 4, L712–714). -/
theorem isExposedPositiveMap_embedMap_via_woronowicz {r n : ℕ} (h : r ≤ n) :
    IsExposedPositiveMap (embedMap h) := by
  rw [isExposedPositiveMap_iff_bidualFace_eq_ray]
  have hS_pos : IsPositiveMap (embedMap h) := isPositiveMap_embedMap h
  have hS_mem : embedMap h ∈ positiveMapCone r n := mem_positiveMapCone_iff.mpr hS_pos
  refine ⟨hS_mem, Set.Subset.antisymm ?_ ?_⟩
  · intro ψ hψ
    have hψ_mem : ψ ∈ positiveMapCone r n := (mem_bidualFace_iff.mp hψ).1
    have hψ_pos : IsPositiveMap ψ := mem_positiveMapCone_iff.mp hψ_mem
    have hsub : woronowiczSubspace (embedMap h) ≤ woronowiczSubspace ψ :=
      (mem_bidualFace_iff_woronowiczSubspace_le hS_mem hψ_mem).mp hψ
    have hker : LinearMap.ker (woronowiczHat (embedMap h)) ≤ LinearMap.ker (woronowiczHat ψ) := by
      rw [ker_woronowiczHat_embedMap_eq_subspace h]
      exact hsub.trans (woronowiczSubspace_le_ker_woronowiczHat ψ)
    obtain ⟨X, hX⟩ := exists_left_mul_of_ker_woronowiczHat_le hker
    have hψH : ∀ a : Matrix (Fin r) (Fin r) ℂ, ψ aᴴ = (ψ a)ᴴ :=
      (isHermitianPreserving_def ψ).mp hψ_pos.isHermitianPreserving
    have hSH : ∀ a : Matrix (Fin r) (Fin r) ℂ, embedMap h aᴴ = (embedMap h a)ᴴ :=
      (isHermitianPreserving_def (embedMap h)).mp hS_pos.isHermitianPreserving
    have hcomm_star : ∀ a : Matrix (Fin r) (Fin r) ℂ,
        X * embedMap h a = embedMap h a * Xᴴ := fun a ↦ by
      calc X * embedMap h a = ψ a := (hX a).symm
        _ = (ψ aᴴ)ᴴ := by rw [hψH a, Matrix.conjTranspose_conjTranspose]
        _ = (X * embedMap h aᴴ)ᴴ := by rw [hX aᴴ]
        _ = (embedMap h aᴴ)ᴴ * Xᴴ := Matrix.conjTranspose_mul X (embedMap h aᴴ)
        _ = embedMap h a * Xᴴ := by rw [hSH a, Matrix.conjTranspose_conjTranspose]
    have hX_lower : ∀ (i : Fin n) (k : Fin r), r ≤ i.1 → X i (Fin.castLE h k) = 0 := by
      intro i k hi
      have h1 := congr_fun (congr_fun (hcomm_star 1) (Fin.castLE h k)) i
      have hL : (X * embedMap h 1) (Fin.castLE h k) i = 0 := by
        simp only [Matrix.mul_apply, embedMap_apply]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hnot : ¬ i.1 < r := Nat.not_lt.mpr hi
        simp [hnot]
      have hR : (embedMap h 1 * Xᴴ) (Fin.castLE h k) i = star (X i (Fin.castLE h k)) := by
        simp only [Matrix.mul_apply, embedMap_apply, Matrix.conjTranspose_apply]
        rw [sum_fin_castLE h (fun x hx ↦ by simp [hx])]
        rw [Finset.sum_eq_single k]
        · simp [k.2]
        · intro x _ hx; simp [k.2, x.2, Ne.symm hx]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hL, hR] at h1
      exact star_eq_zero.mp h1.symm
    let X₀ : Matrix (Fin r) (Fin r) ℂ := compressMap h X
    have hX₀_herm : X₀ = X₀ᴴ := by
      ext i j
      have h1 := congr_fun (congr_fun (hcomm_star 1) (Fin.castLE h i)) (Fin.castLE h j)
      have hL : (X * embedMap h 1) (Fin.castLE h i) (Fin.castLE h j) = X₀ i j := by
        simp only [Matrix.mul_apply, embedMap_apply, X₀, compressMap_apply]
        rw [sum_fin_castLE h (fun x hx ↦ by simp [hx])]
        rw [Finset.sum_eq_single j]
        · simp [j.2]
        · intro x _ hx; simp [x.2, j.2, hx]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hR : (embedMap h 1 * Xᴴ) (Fin.castLE h i) (Fin.castLE h j) = X₀ᴴ i j := by
        simp only [Matrix.mul_apply, embedMap_apply, Matrix.conjTranspose_apply, X₀,
          compressMap_apply]
        rw [sum_fin_castLE h (fun x hx ↦ by simp [hx])]
        rw [Finset.sum_eq_single i]
        · simp [i.2]
        · intro x _ hx; simp [i.2, x.2, Ne.symm hx]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [← hL, ← hR]
      exact h1
    have hX₀_comm : ∀ a : Matrix (Fin r) (Fin r) ℂ, X₀ * a = a * X₀ := by
      intro a
      ext i j
      have h1 := congr_fun (congr_fun (hcomm_star a) (Fin.castLE h i)) (Fin.castLE h j)
      have hL : (X * embedMap h a) (Fin.castLE h i) (Fin.castLE h j) = (X₀ * a) i j := by
        simp only [Matrix.mul_apply, embedMap_apply, X₀, compressMap_apply]
        rw [sum_fin_castLE h (fun x hx ↦ by simp [hx])]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2, j.2]
      have hR : (embedMap h a * Xᴴ) (Fin.castLE h i) (Fin.castLE h j) = (a * X₀ᴴ) i j := by
        simp only [Matrix.mul_apply, embedMap_apply, Matrix.conjTranspose_apply, X₀,
          compressMap_apply]
        rw [sum_fin_castLE h (fun x hx ↦ by simp [hx])]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [i.2, k.2]
      rw [hL, hR, ← hX₀_herm] at h1
      exact h1
    obtain ⟨c, hc⟩ := (isIrreducibleMap_def _).mp (isIrreducibleMap_id r) X₀ hX₀_comm
    have hψ_eq : ∀ a : Matrix (Fin r) (Fin r) ℂ, ψ a = c • embedMap h a := by
      intro a
      rw [hX a]
      ext i j
      simp only [Matrix.mul_apply, Matrix.smul_apply, embedMap_apply, smul_eq_mul]
      by_cases hi : i.1 < r
      · by_cases hj : j.1 < r
        · simp only [hi, hj, ↓reduceDIte]
          rw [sum_fin_castLE h (fun k hk ↦ by simp [hk])]
          have hX_ent : ∀ k : Fin r, X i (Fin.castLE h k) =
              if (⟨i.1, hi⟩ : Fin r) = k then c else 0 := fun k ↦ by
            have hck := congr_fun (congr_fun hc ⟨i.1, hi⟩) k
            have hi_eq : Fin.castLE h ⟨i.1, hi⟩ = i := Fin.ext rfl
            simpa [X₀, compressMap_apply, hi_eq, Matrix.one_apply] using hck
          rw [Finset.sum_eq_single ⟨i.1, hi⟩]
          · simp only [Fin.val_castLE, hi, ↓reduceDIte]
            rw [hX_ent ⟨i.1, hi⟩]
            simp
          · intro k _ hk
            rw [hX_ent k]
            simp [Ne.symm hk]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · simp only [hi, hj, ↓reduceDIte, mul_zero]
          exact Finset.sum_eq_zero fun k _ ↦ by simp
      · simp only [hi, ↓reduceDIte, mul_zero]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hkr : k.1 < r
        · have hk_eq : k = Fin.castLE h ⟨k.1, hkr⟩ := Fin.ext rfl
          rw [hk_eq, hX_lower i ⟨k.1, hkr⟩ (Nat.le_of_not_lt hi), zero_mul]
        · simp [hkr]
    rw [mem_nonnegRay_iff]
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨0, le_rfl, ?_⟩
      ext a i j
      rw [hψ_eq a]
      simp [embedMap_apply]
    · have hpos1 : (ψ 1).PosSemidef := hψ_pos.apply Matrix.PosSemidef.one
      have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      let z0 : Fin n := ⟨0, lt_of_lt_of_le hrpos h⟩
      let e0 : Fin n → ℂ := Pi.single z0 (1 : ℂ)
      have hc_nonneg : (0 : ℂ) ≤ c := by
        have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpos1).2 e0
        have hval : star e0 ⬝ᵥ (ψ 1 *ᵥ e0) = c := by
          rw [hψ_eq 1]
          simp only [e0, dotProduct, Matrix.mulVec, Pi.star_apply, Pi.single_apply,
            Matrix.smul_apply, embedMap_apply, smul_eq_mul]
          rw [Finset.sum_eq_single z0]
          · rw [Finset.sum_eq_single z0]
            · simp [z0, hrpos]
            · intro y _ hy; simp [hy]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro x _ hx; simp [hx]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rwa [hval] at hq
      rw [Complex.le_def] at hc_nonneg
      have hc_eq : c = (c.re : ℂ) := Complex.ext rfl hc_nonneg.2.symm
      refine ⟨c.re, hc_nonneg.1, ?_⟩
      ext a i j
      rw [hψ_eq a, hc_eq]
      simp [Complex.real_smul]
  · intro ψ hψ
    rw [mem_nonnegRay_iff] at hψ
    rcases hψ with ⟨t, ht, rfl⟩
    rw [mem_bidualFace_iff]
    refine ⟨?_, fun ϱ hϱ ↦ ?_⟩
    · by_cases ht0 : t = 0
      · rw [ht0, zero_smul]; exact zero_mem_positiveMapCone r n
      · exact (positiveMapCone r n).smul_mem (lt_of_le_of_ne ht (Ne.symm ht0)) hS_mem
    · rw [mem_dualFace_iff] at hϱ
      rw [mapPairing_def, choiMatrix_real_smul, matrixPairing_smul_right,
        ← mapPairing_def, mapPairing_comm, hϱ.2, mul_zero]

/-! ### Direct Woronowicz Proof for `T : M_m → M_r` (`r ≤ m`) -/

/-- Subspace `V_i^T = span{|ξ⟩ ⊗ |ξ̄⟩ ⊗ |η_i⟩} ⊂ ℂ^m ⊗ ℂ^m ⊗ ℂ^r` (Section 4, L717). -/
def woroViT {r m : ℕ} (h : r ≤ m) (i : Fin r) :
    Submodule ℂ (EuclideanSpace ℂ (Fin m × Fin m × Fin r)) :=
  Submodule.span ℂ
    {v | ∃ α : Fin m → ℂ,
      v = tensorCoordEquiv m r (vecProj (woroXi m α) ⊗ₜ[ℂ] woroEta i (α ∘ Fin.castLE h))}

/-- Orthogonal defect vectors `|ζ_k⟩ = ∑_{j < r} |k, j, j⟩ ∈ ℂ^m ⊗ ℂ^m ⊗ ℂ^r` for `k : Fin m`
(Section 4, L728). -/
def zetaVecT {r m : ℕ} (h : r ≤ m) (k : Fin m) :
    EuclideanSpace ℂ (Fin m × Fin m × Fin r) :=
  ∑ j : Fin r, EuclideanSpace.single (k, Fin.castLE h j, j) (1 : ℂ)

private def projSpace {r m : ℕ} (h : r ≤ m) :
    EuclideanSpace ℂ (Fin m × Fin m × Fin m) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin m × Fin m × Fin r) where
  toFun u := WithLp.toLp 2 fun p ↦ u (p.1, p.2.1, Fin.castLE h p.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma projSpace_apply {r m : ℕ} (h : r ≤ m)
    (u : EuclideanSpace ℂ (Fin m × Fin m × Fin m)) (x y : Fin m) (z : Fin r) :
    projSpace h u (x, y, z) = u (x, y, Fin.castLE h z) :=
  rfl

private lemma woroEta_castLE {r m : ℕ} (h : r ≤ m) (i : Fin r) (α : Fin m → ℂ) (z : Fin r) :
    woroEta (Fin.castLE h i) α (Fin.castLE h z) = woroEta i (α ∘ Fin.castLE h) z := by
  by_cases hz0 : z.1 = 0
  · simp [woroEta_apply, hz0]
  · by_cases hzi : z = i
    · subst hzi; simp [woroEta_apply, hz0]
    · have hne : Fin.castLE h z ≠ Fin.castLE h i := fun heq ↦ hzi (Fin.castLE_injective h heq)
      simp [woroEta_apply, hz0, hzi, hne]

private lemma woroViT_le_map_woronowiczSubspace {r m : ℕ} (h : r ≤ m) {i : Fin r} (hi : i.1 ≠ 0) :
    woroViT h i ≤
      (woronowiczSubspace (compressMap h)).map (tensorCoordEquiv m r).toLinearMap := by
  rw [woroViT, Submodule.span_le]
  rintro v ⟨α, rfl⟩
  refine ⟨vecProj (woroXi m α) ⊗ₜ[ℂ] woroEta i (α ∘ Fin.castLE h), ?_, rfl⟩
  rw [woronowiczSubspace_def]
  refine Submodule.subset_span
    ⟨vecProj (woroXi m α), woroEta i (α ∘ Fin.castLE h), vecProj_posSemidef _, ?_, rfl⟩
  ext x
  simp only [Matrix.mulVec, dotProduct, compressMap_apply, vecProj_apply, Pi.zero_apply]
  let z0 : Fin r := ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.2⟩
  have hne : z0 ≠ i := fun heq ↦ hi (congr_arg Fin.val heq).symm
  calc ∑ y : Fin r, woroXi m α (Fin.castLE h x) * star (woroXi m α (Fin.castLE h y)) *
          woroEta i (α ∘ Fin.castLE h) y
      = woroXi m α (Fin.castLE h x) * star (woroXi m α (Fin.castLE h z0)) *
          woroEta i (α ∘ Fin.castLE h) z0 +
        woroXi m α (Fin.castLE h x) * star (woroXi m α (Fin.castLE h i)) *
          woroEta i (α ∘ Fin.castLE h) i := by
        rw [← Finset.sum_subset (s₁ := {z0, i}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne]
        · intro y _ hy
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          have hy0 : y.1 ≠ 0 := fun h0 ↦ hy.1 (Fin.ext h0)
          simp [woroEta_apply, hy0, hy.2]
    _ = 0 := by simp [woroXi_apply, woroEta_apply, z0, hi]

/-- Dimension of `V_i^T`: `dim V_i^T = m (2m - 1)` for `2 ≤ r ≤ m` and `i ≠ 0` (Section 4,
L718). -/
theorem finrank_woroViT {r m : ℕ} (hr : 2 ≤ r) (h : r ≤ m) {i : Fin r} (hi : i.1 ≠ 0) :
    Module.finrank ℂ (woroViT h i) = m * (2 * m - 1) := by
  let iM : Fin m := Fin.castLE h i
  have hmap_eq : (woroVi iM).map (projSpace h) = woroViT h i := by
    rw [woroVi_def, Submodule.map_span, woroViT]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    have hgen : ∀ α : Fin m → ℂ,
        projSpace h (tensorCoordEquiv m m (vecProj (woroXi m α) ⊗ₜ[ℂ] woroEta iM α)) =
          tensorCoordEquiv m r (vecProj (woroXi m α) ⊗ₜ[ℂ] woroEta i (α ∘ Fin.castLE h)) := by
      intro α
      ext ⟨x, y, z⟩
      change projSpace h (tensorCoordEquiv m m (vecProj (woroXi m α) ⊗ₜ[ℂ] woroEta iM α))
          (x, y, z) =
        tensorCoordEquiv m r (vecProj (woroXi m α) ⊗ₜ[ℂ] woroEta i (α ∘ Fin.castLE h)) (x, y, z)
      rw [projSpace_apply, tensorCoordEquiv_vecProj_tmul_apply, tensorCoordEquiv_vecProj_tmul_apply]
      rw [woroEta_castLE h i α z]
    constructor
    · rintro ⟨_, ⟨α, rfl⟩, rfl⟩; exact ⟨α, hgen α⟩
    · rintro ⟨α, rfl⟩; exact ⟨_, ⟨α, rfl⟩, hgen α⟩
  have hdisj : Disjoint (woroVi iM) (LinearMap.ker (projSpace h)) := by
    rw [Submodule.disjoint_def]
    intro u hu hker
    have hzero_ge : ∀ (x y z : Fin m), r ≤ z.1 → u (x, y, z) = 0 := by
      rw [woroVi_def] at hu
      refine Submodule.span_induction ?_ (fun _ _ _ _ ↦ rfl)
        (fun a b _ _ ha hb x y z hz ↦ by simp [ha x y z hz, hb x y z hz])
        (fun c a _ ha x y z hz ↦ by simp [ha x y z hz]) hu
      rintro _ ⟨α, rfl⟩ x y z hz
      rw [tensorCoordEquiv_vecProj_tmul_apply]
      have hz0 : z.1 ≠ 0 := by omega
      have hzi : z ≠ iM := fun heq ↦ by have := congr_arg Fin.val heq; simp [iM] at this; omega
      simp [woroEta_apply, hz0, hzi]
    ext ⟨x, y, z⟩
    by_cases hzr : z.1 < r
    · have h0 : projSpace h u (x, y, ⟨z.1, hzr⟩) = 0 :=
        congr_fun (congr_arg WithLp.ofLp (LinearMap.mem_ker.mp hker)) (x, y, ⟨z.1, hzr⟩)
      rw [projSpace_apply] at h0
      have hcast : Fin.castLE h ⟨z.1, hzr⟩ = z := Fin.ext rfl
      rwa [hcast] at h0
    · exact hzero_ge x y z (Nat.le_of_not_lt hzr)
  let f : woroVi iM →ₗ[ℂ] EuclideanSpace ℂ (Fin m × Fin m × Fin r) :=
    (projSpace h).comp (woroVi iM).subtype
  have hker_bot : LinearMap.ker f = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply Subtype.ext
    exact (Submodule.disjoint_def.mp hdisj) x.1 x.2 (LinearMap.mem_ker.mp hx)
  have hrange_eq : LinearMap.range f = woroViT h i := by
    rw [← hmap_eq]
    ext v
    simp [f, LinearMap.mem_range, Submodule.mem_map]
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange_eq, hker_bot, finrank_bot, add_zero] at hnull
  rw [hnull]
  exact finrank_woroVi_id (le_trans hr h) hi

private lemma mem_woroViT_orthogonal_coords {r m : ℕ} (hr : 2 ≤ r) (h : r ≤ m) {i : Fin r}
    (hi : i.1 ≠ 0) {v : EuclideanSpace ℂ (Fin m × Fin m × Fin r)} (hv : v ∈ (woroViT h i)ᗮ) :
    (∀ x : Fin m, v (x, ⟨0, by omega⟩, ⟨0, by omega⟩) = v (x, Fin.castLE h i, i)) ∧
    (∀ x y : Fin m, y.1 ≠ 0 → v (x, y, ⟨0, by omega⟩) = 0) ∧
    (∀ x y : Fin m, y ≠ Fin.castLE h i → v (x, y, i) = 0) := by
  let iM : Fin m := Fin.castLE h i
  let liftV : EuclideanSpace ℂ (Fin m × Fin m × Fin m) :=
    WithLp.toLp 2 fun p ↦ if hz : p.2.2.1 < r then v (p.1, p.2.1, ⟨p.2.2.1, hz⟩) else 0
  have hlift : liftV ∈ (woroVi iM)ᗮ := by
    rw [woroVi_def, Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
      rw [inner_add_left, hx, hy, add_zero]) (fun c _ _ hx ↦ by
      rw [inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨α, rfl⟩
    have h0 : inner ℂ
        (tensorCoordEquiv m r (vecProj (woroXi m α) ⊗ₜ[ℂ] woroEta i (α ∘ Fin.castLE h))) v = 0 :=
      (Submodule.mem_orthogonal _ _).mp hv _ (Submodule.subset_span ⟨α, rfl⟩)
    rw [← h0, PiLp.inner_apply, PiLp.inner_apply]
    simp only [Fintype.sum_prod_type, tensorCoordEquiv_vecProj_tmul_apply, RCLike.inner_apply,
      liftV]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [sum_fin_castLE h (fun z hz ↦ by simp [hz])]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [Fin.val_castLE, z.2, ↓reduceDIte]
    rw [woroEta_castLE h i α z]
  have hcoords := woroVi_orthogonal_coords_of_mem (le_trans hr h) hi hlift
  have hz0r : (0 : ℕ) < r := by omega
  simpa [liftV, hz0r, iM, i.2] using hcoords

private lemma zetaVecT_mem_orthogonal_woronowiczSubspace {r m : ℕ} (h : r ≤ m) (k : Fin m) :
    zetaVecT h k ∈
      ((woronowiczSubspace (compressMap h)).map (tensorCoordEquiv m r).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]
  rintro u ⟨t, ht, rfl⟩
  rw [woronowiczSubspace_def] at ht
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
    rw [map_add, inner_add_left, hx, hy, add_zero]) (fun c _ _ hx ↦ by
    rw [map_smul, inner_smul_left, hx, mul_zero]) ht
  rintro _ ⟨a, η, ha, h0, rfl⟩
  let ηPad : Fin m → ℂ := fun y ↦ if hy : y.1 < r then η ⟨y.1, hy⟩ else 0
  have hquad : star ηPad ⬝ᵥ (a *ᵥ ηPad) = 0 := by
    have hEq : star ηPad ⬝ᵥ (a *ᵥ ηPad) = star η ⬝ᵥ (compressMap h a *ᵥ η) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, compressMap_apply, ηPad]
      rw [sum_fin_castLE h (fun x hx ↦ by simp [hx])]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_castLE, i.2, ↓reduceDIte]
      congr 1
      rw [sum_fin_castLE h (fun y hy ↦ by simp [hy])]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
    rw [hEq, h0, dotProduct_zero]
  have hmv : a *ᵥ ηPad = 0 := ha.dotProduct_mulVec_zero_iff.mp hquad
  have hinner : inner ℂ (zetaVecT h k) (tensorCoordEquiv m r (a ⊗ₜ[ℂ] η)) = (a *ᵥ ηPad) k := by
    simp only [zetaVecT, sum_inner, EuclideanSpace.inner_single_left, tensorCoordEquiv_tmul_apply,
      map_one, one_mul, Matrix.mulVec, dotProduct, ηPad]
    symm
    rw [sum_fin_castLE h (fun y hy ↦ by simp [hy])]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
  rw [← inner_conj_symm]
  change (starRingEnd ℂ) (inner ℂ (zetaVecT h k) (tensorCoordEquiv m r (a ⊗ₜ[ℂ] η))) = 0
  rw [hinner, hmv, Pi.zero_apply, map_zero]

private lemma zetaVecT_ne_zero {r m : ℕ} (hr : 1 ≤ r) (h : r ≤ m) (k : Fin m) :
    zetaVecT h k ≠ 0 := by
  intro heq
  let z0 : Fin r := ⟨0, by omega⟩
  have h0 := congr_fun (congr_arg WithLp.ofLp heq) (k, Fin.castLE h z0, z0)
  simp only [zetaVecT, WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply, Prod.mk.injEq,
    PiLp.zero_apply] at h0
  rw [Finset.sum_eq_single z0] at h0
  · simp at h0
  · intro j _ hj; simp [Ne.symm hj]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma zetaVecT_inner_eq_zero {r m : ℕ} (h : r ≤ m) {k₁ k₂ : Fin m} (hk : k₁ ≠ k₂) :
    inner ℂ (zetaVecT h k₁) (zetaVecT h k₂) = 0 := by
  simp only [zetaVecT, inner_sum, sum_inner, EuclideanSpace.inner_single_left,
    PiLp.single_apply, Prod.mk.injEq]
  refine Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ by simp [hk]

/-- Dimension of `N_T`: `dim N_T = m^2 r - m` for `2 ≤ r ≤ m` (Section 4, L732). -/
theorem finrank_woronowiczSubspace_compressMap {r m : ℕ} (hr : 2 ≤ r) (h : r ≤ m) :
    Module.finrank ℂ (woronowiczSubspace (compressMap h)) = m ^ 2 * r - m := by
  have horth_eq :
      ((woronowiczSubspace (compressMap h)).map (tensorCoordEquiv m r).toLinearMap)ᗮ =
        Submodule.span ℂ (Set.range (zetaVecT h)) := by
    apply le_antisymm
    · intro v hv
      have hmem : ∀ (i : Fin r), i.1 ≠ 0 → v ∈ (woroViT h i)ᗮ := fun i hi ↦
        Submodule.orthogonal_le (woroViT_le_map_woronowiczSubspace h hi) hv
      let z0m : Fin m := ⟨0, by omega⟩
      let z0r : Fin r := ⟨0, by omega⟩
      let i1 : Fin r := ⟨1, by omega⟩
      have hi1 : i1.1 ≠ 0 := by simp [i1]
      have hdecomp : v = ∑ k : Fin m, v (k, z0m, z0r) • zetaVecT h k := by
        ext ⟨x, y, z⟩
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, zetaVecT, PiLp.single_apply, Prod.mk.injEq]
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single z]
          · by_cases hyz : y = Fin.castLE h z
            · subst y
              by_cases hz0 : z.1 = 0
              · have hzr0 : z = z0r := Fin.ext hz0
                have hzm0 : Fin.castLE h z0r = z0m := Fin.ext rfl
                simp [hzr0, hzm0]
              · have heq := (mem_woroViT_orthogonal_coords hr h hz0 (hmem z hz0)).1 x
                simpa [z0m, z0r] using heq.symm
            · simp only [true_and, hyz, false_and, ↓reduceIte, mul_zero]
              by_cases hz0 : z.1 = 0
              · have hzr0 : z = z0r := Fin.ext hz0
                subst z
                have hy0 : y.1 ≠ 0 := fun h0 ↦ hyz (Fin.ext h0)
                exact (mem_woroViT_orthogonal_coords hr h hi1 (hmem i1 hi1)).2.1 x y hy0
              · exact (mem_woroViT_orthogonal_coords hr h hz0 (hmem z hz0)).2.2 x y hyz
          · intro j _ hj; simp [Ne.symm hj]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro k _ hk
          have h0 : ∑ j : Fin r, (if x = k ∧ y = Fin.castLE h j ∧ z = j then (1 : ℂ) else 0) =
              0 := Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hk]
          rw [h0, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hdecomp]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact zetaVecT_mem_orthogonal_woronowiczSubspace h k
  have heq : Module.finrank ℂ (woronowiczSubspace (compressMap h)) =
      Module.finrank ℂ
        ((woronowiczSubspace (compressMap h)).map (tensorCoordEquiv m r).toLinearMap) :=
    (Submodule.equivMapOfInjective _ (tensorCoordEquiv m r).injective _).finrank_eq
  rw [heq]
  have htot := Submodule.finrank_add_finrank_orthogonal
    ((woronowiczSubspace (compressMap h)).map (tensorCoordEquiv m r).toLinearMap)
  have hfin_span : Module.finrank ℂ (Submodule.span ℂ (Set.range (zetaVecT h))) = m := by
    rw [finrank_span_pairwise_orthogonal' (zetaVecT h) (zetaVecT_ne_zero (by omega) h)
      (fun _ _ hk ↦ zetaVecT_inner_eq_zero h hk), Fintype.card_fin]
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin m × Fin m × Fin r)) = m ^ 2 * r := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    ring
  rw [horth_eq, hfin_span, hdim] at htot
  omega

private lemma woronowiczHat_compressMap_eq_inner_zetaVecT {r m : ℕ} (h : r ≤ m)
    (t : Matrix (Fin m) (Fin m) ℂ ⊗[ℂ] (Fin r → ℂ)) (j : Fin r) :
    woronowiczHat (compressMap h) t j =
      inner ℂ (zetaVecT h (Fin.castLE h j)) (tensorCoordEquiv m r t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a η =>
    simp only [woronowiczHat_tmul, Matrix.mulVec, dotProduct, compressMap_apply, zetaVecT,
      sum_inner, EuclideanSpace.inner_single_left, tensorCoordEquiv_tmul_apply, map_one, one_mul]
  | add x y hx hy => simp [hx, hy, inner_add_right]

private lemma map_ker_woronowiczHat_compressMap_eq_orthogonal {r m : ℕ} (h : r ≤ m) :
    (LinearMap.ker (woronowiczHat (compressMap h))).map (tensorCoordEquiv m r).toLinearMap =
      (Submodule.span ℂ (Set.range fun j : Fin r ↦ zetaVecT h (Fin.castLE h j)))ᗮ := by
  ext v
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
      rw [inner_add_left, hx, hy, add_zero]) (fun c _ _ hx ↦ by
      rw [inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨j, rfl⟩
    change inner ℂ (zetaVecT h (Fin.castLE h j)) (tensorCoordEquiv m r t) = 0
    rw [← woronowiczHat_compressMap_eq_inner_zetaVecT]
    exact congr_fun (LinearMap.mem_ker.mp ht) j
  · intro hv
    refine ⟨(tensorCoordEquiv m r).symm v, ?_, (tensorCoordEquiv m r).apply_symm_apply v⟩
    change (tensorCoordEquiv m r).symm v ∈ LinearMap.ker (woronowiczHat (compressMap h))
    rw [LinearMap.mem_ker]
    ext j
    rw [woronowiczHat_compressMap_eq_inner_zetaVecT, (tensorCoordEquiv m r).apply_symm_apply]
    exact (Submodule.mem_orthogonal _ _).mp hv (zetaVecT h (Fin.castLE h j))
      (Submodule.subset_span ⟨j, rfl⟩)

/-- Dimension of `ker T̂`: `dim (ker T̂) = m^2 r - r` for `r ≤ m` (Section 4, L732). -/
theorem finrank_ker_woronowiczHat_compressMap {r m : ℕ} (h : r ≤ m) :
    Module.finrank ℂ (LinearMap.ker (woronowiczHat (compressMap h))) = m ^ 2 * r - r := by
  have heq : Module.finrank ℂ (LinearMap.ker (woronowiczHat (compressMap h))) =
      Module.finrank ℂ
        ((LinearMap.ker (woronowiczHat (compressMap h))).map (tensorCoordEquiv m r).toLinearMap) :=
    (Submodule.equivMapOfInjective _ (tensorCoordEquiv m r).injective _).finrank_eq
  rw [heq, map_ker_woronowiczHat_compressMap_eq_orthogonal]
  have htot := Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℂ (Set.range fun j : Fin r ↦ zetaVecT h (Fin.castLE h j)))
  have hfin_span : Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun j : Fin r ↦ zetaVecT h (Fin.castLE h j))) = r := by
    by_cases hr : r = 0
    · subst hr
      have hbot : Submodule.span ℂ (Set.range fun j : Fin 0 ↦ zetaVecT h (Fin.castLE h j)) = ⊥ :=
        Submodule.eq_bot_of_subsingleton
      rw [hbot, finrank_bot]
    · rw [finrank_span_pairwise_orthogonal' (fun j : Fin r ↦ zetaVecT h (Fin.castLE h j))
        (fun j ↦ zetaVecT_ne_zero (Nat.pos_of_ne_zero hr) h _)
        (fun _ _ hj ↦ zetaVecT_inner_eq_zero h (fun heq ↦ hj (Fin.castLE_injective h heq))),
        Fintype.card_fin]
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin m × Fin m × Fin r)) = m ^ 2 * r := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    ring
  rw [hfin_span, hdim] at htot
  omega

/-- For `r ≤ k`, `|ζ_k⟩` belongs to `ker T̂` and is orthogonal to `N_T` (Section 4, L734). -/
theorem zetaVecT_mem_ker_and_orth {r m : ℕ} (h : r ≤ m) {k : Fin m} (hk : r ≤ k.1) :
    (tensorCoordEquiv m r).symm (zetaVecT h k) ∈ LinearMap.ker (woronowiczHat (compressMap h)) ∧
      zetaVecT h k ∈
        ((woronowiczSubspace (compressMap h)).map (tensorCoordEquiv m r).toLinearMap)ᗮ := by
  refine ⟨?_, zetaVecT_mem_orthogonal_woronowiczSubspace h k⟩
  rw [LinearMap.mem_ker]
  ext j
  rw [woronowiczHat_compressMap_eq_inner_zetaVecT, (tensorCoordEquiv m r).apply_symm_apply]
  have hne : Fin.castLE h j ≠ k := fun heq ↦ by
    have := congr_arg Fin.val heq; simp at this; omega
  exact zetaVecT_inner_eq_zero h hne

/-- Strict inclusion `N_T < ker T̂` whenever `1 ≤ r < m` (Section 4, L716 & L732–734). -/
theorem woronowiczSubspace_compressMap_lt_ker {r m : ℕ} (hr : 1 ≤ r) (h : r < m) :
    woronowiczSubspace (compressMap h.le) < LinearMap.ker (woronowiczHat (compressMap h.le)) := by
  refine lt_of_le_of_ne (woronowiczSubspace_le_ker_woronowiczHat _) ?_
  intro heq
  let k : Fin m := ⟨r, h⟩
  obtain ⟨hker, horth⟩ := zetaVecT_mem_ker_and_orth h.le (k := k) le_rfl
  rw [← heq] at hker
  have hmem : zetaVecT h.le k ∈
      (woronowiczSubspace (compressMap h.le)).map (tensorCoordEquiv m r).toLinearMap :=
    ⟨(tensorCoordEquiv m r).symm (zetaVecT h.le k), hker,
      (tensorCoordEquiv m r).apply_symm_apply _⟩
  have h0 : inner ℂ (zetaVecT h.le k) (zetaVecT h.le k) = 0 :=
    (Submodule.mem_orthogonal _ _).mp horth _ hmem
  exact zetaVecT_ne_zero hr h.le k (inner_self_eq_zero.mp h0)

private lemma matrix_eq_zero_of_forall_dotProduct_mulVec_eq_zero {r : ℕ}
    {B : Matrix (Fin r) (Fin r) ℂ} (hB : ∀ η : Fin r → ℂ, star η ⬝ᵥ (B *ᵥ η) = 0) :
    B = 0 := by
  ext i j
  have hdiag : ∀ k : Fin r, B k k = 0 := fun k ↦ by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hB (Pi.single k 1)
  have hpair : ∀ x y : Fin r, star (Pi.single x (1 : ℂ)) ⬝ᵥ (B *ᵥ Pi.single y (1 : ℂ)) = B x y :=
    fun x y ↦ by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have h1 := hB (Pi.single i 1 + Pi.single j 1)
  have h2 := hB (Pi.single i 1 + Complex.I • Pi.single j 1)
  have hexp : ∀ u v : Fin r → ℂ,
      star (u + v) ⬝ᵥ (B *ᵥ (u + v)) =
        star u ⬝ᵥ (B *ᵥ u) + star u ⬝ᵥ (B *ᵥ v) + star v ⬝ᵥ (B *ᵥ u) + star v ⬝ᵥ (B *ᵥ v) := by
    intro u v; simp [Matrix.mulVec_add, dotProduct_add, add_dotProduct]; ring
  rw [hexp] at h1 h2
  have hsum : B i j + B j i = 0 := by simpa [hpair, hdiag] using h1
  have hI : Complex.I * B i j - Complex.I * B j i = 0 := by
    have ha : star (Pi.single i (1 : ℂ)) ⬝ᵥ (B *ᵥ (Complex.I • Pi.single j (1 : ℂ))) =
        Complex.I * B i j := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply, mul_comm]
    have hb : star (Complex.I • Pi.single j (1 : ℂ)) ⬝ᵥ (B *ᵥ Pi.single i (1 : ℂ)) =
        -Complex.I * B j i := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hx; simp [hx]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hc : star (Complex.I • Pi.single j (1 : ℂ)) ⬝ᵥ
        (B *ᵥ (Complex.I • Pi.single j (1 : ℂ))) = B j j := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp [mul_left_comm]
      · intro x _ hx; simp [hx]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hpair i i, ha, hb, hc, hdiag i, hdiag j] at h2
    linear_combination h2
  have hdiff : B i j - B j i = 0 :=
    (mul_eq_zero.mp (show Complex.I * (B i j - B j i) = 0 by linear_combination hI)).resolve_left
      Complex.I_ne_zero
  change B i j = 0
  exact (mul_eq_zero.mp (show (2 : ℂ) * B i j = 0 by linear_combination hsum + hdiff)).resolve_left
    two_ne_zero

private lemma psi_single_eq_zero_of_ge {r m : ℕ} (h : r ≤ m) {ψ : MatMap m r}
    (hψ : ψ ∈ bidualFace (compressMap h)) {k : Fin m} (hk : r ≤ k.1) (y : Fin m) :
    ψ (Matrix.single k y 1) = 0 ∧ ψ (Matrix.single y k 1) = 0 := by
  have hψ_mem : ψ ∈ positiveMapCone m r := (mem_bidualFace_iff.mp hψ).1
  have hψ_pos : IsPositiveMap ψ := mem_positiveMapCone_iff.mp hψ_mem
  have hT_mem : compressMap h ∈ positiveMapCone m r :=
    mem_positiveMapCone_iff.mpr (isPositiveMap_compressMap h)
  have hsub : woronowiczSubspace (compressMap h) ≤ woronowiczSubspace ψ :=
    (mem_bidualFace_iff_woronowiczSubspace_le hT_mem hψ_mem).mp hψ
  have hψkk : ψ (Matrix.single k k 1) = 0 := by
    have hkk_eq : Matrix.single k k (1 : ℂ) = vecProj (Pi.single k 1) := by
      ext a b
      simp only [Matrix.single, Matrix.of_apply, vecProj_apply, Pi.single_apply]
      by_cases ha : a = k <;> by_cases hb : b = k
      · subst ha; subst hb; simp
      · subst ha; simp [hb, Ne.symm hb]
      · subst hb; simp [ha, Ne.symm ha]
      · simp [ha, hb, Ne.symm ha]
    have hpsd : (Matrix.single k k (1 : ℂ)).PosSemidef := hkk_eq ▸ vecProj_posSemidef _
    have hT0 : compressMap h (Matrix.single k k 1) = 0 := by
      ext a b
      simp only [compressMap_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
      have hne : k ≠ Fin.castLE h a := fun heq ↦ by
        have := congr_arg Fin.val heq; simp at this; omega
      simp [hne]
    have hmv0 : ∀ η : Fin r → ℂ, ψ (Matrix.single k k 1) *ᵥ η = 0 := fun η ↦ by
      have hmem : Matrix.single k k (1 : ℂ) ⊗ₜ[ℂ] η ∈ woronowiczSubspace (compressMap h) := by
        rw [woronowiczSubspace_def]
        exact Submodule.subset_span ⟨Matrix.single k k 1, η, hpsd, by simp [hT0], rfl⟩
      have hker := woronowiczSubspace_le_ker_woronowiczHat ψ (hsub hmem)
      simpa [LinearMap.mem_ker] using hker
    ext i j
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congr_fun (hmv0 (Pi.single j 1)) i
  have hM_row_col : ∀ η : Fin r → ℂ,
      star η ⬝ᵥ (ψ (Matrix.single k y 1) *ᵥ η) = 0 ∧
      star η ⬝ᵥ (ψ (Matrix.single y k 1) *ᵥ η) = 0 := by
    intro η
    let M : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.of fun a b ↦ star η ⬝ᵥ (ψ (Matrix.single a b 1) *ᵥ η)
    have hM_psd : M.PosSemidef := by
      apply posSemidef_of_forall_dotProduct_mulVec_nonneg
      intro ξ
      have hquad_eq : star ξ ⬝ᵥ (M *ᵥ ξ) = star η ⬝ᵥ (ψ (vecProj (star ξ)) *ᵥ η) := by
        have hdecomp : vecProj (star ξ) =
            ∑ a : Fin m, ∑ b : Fin m, (star (ξ a) * ξ b) • Matrix.single a b (1 : ℂ) := by
          ext a b
          simp only [vecProj_apply, Pi.star_apply, star_star, Matrix.sum_apply, Matrix.smul_apply,
            Matrix.single, Matrix.of_apply, smul_eq_mul]
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b]
            · simp
            · intro c _ hc; simp [hc]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro c _ hc; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hc]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hlin : ∀ (S : Finset (Fin m)) (f : Fin m → Matrix (Fin m) (Fin m) ℂ),
            star η ⬝ᵥ (ψ (∑ x ∈ S, f x) *ᵥ η) = ∑ x ∈ S, star η ⬝ᵥ (ψ (f x) *ᵥ η) := by
          intro S f
          rw [map_sum]
          simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        rw [hdecomp, hlin]
        simp_rw [hlin]
        simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply, Pi.star_apply, map_smul,
          Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
      rw [hquad_eq]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hψ_pos.apply (vecProj_posSemidef _))).2 η
    have hMkk : M k k = 0 := by simp [M, hψkk]
    have hrc := posSemidef_row_col_eq_zero_of_diag_eq_zero hM_psd hMkk
    exact ⟨hrc.1 y, hrc.2 y⟩
  exact ⟨matrix_eq_zero_of_forall_dotProduct_mulVec_eq_zero fun η ↦ (hM_row_col η).1,
    matrix_eq_zero_of_forall_dotProduct_mulVec_eq_zero fun η ↦ (hM_row_col η).2⟩

/-- For `ψ ∈ T''` and `r ≤ k`, `|ζ_k⟩ ∈ ker ψ̂` (Section 4, L735). -/
theorem zetaVecT_mem_ker_of_mem_bidualFace {r m : ℕ} (h : r ≤ m) {ψ : MatMap m r}
    (hψ : ψ ∈ bidualFace (compressMap h)) {k : Fin m} (hk : r ≤ k.1) :
    (tensorCoordEquiv m r).symm (zetaVecT h k) ∈ LinearMap.ker (woronowiczHat ψ) := by
  rw [LinearMap.mem_ker, zetaVecT, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [tensorCoordEquiv_symm_single, woronowiczHat_tmul,
    (psi_single_eq_zero_of_ge h hψ hk (Fin.castLE h j)).1, Matrix.zero_mulVec]

/-- The compression map `T : M_m → M_r` (`r ≤ m`) is unital (Section 4, L737). -/
theorem isUnitalMap_compressMap {r m : ℕ} (h : r ≤ m) : IsUnitalMap (compressMap h) := by
  rw [isUnitalMap_def]
  ext i j
  simp only [compressMap_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : Fin.castLE h i ≠ Fin.castLE h j := fun heq ↦ hij (Fin.castLE_injective h heq)
    simp [hij, hne]

/-- The compression map `T : M_m → M_r` (`r ≤ m`) is irreducible (Section 4, L737). -/
theorem isIrreducibleMap_compressMap {r m : ℕ} (h : r ≤ m) : IsIrreducibleMap (compressMap h) := by
  rw [isIrreducibleMap_def]
  intro X hX
  apply (isIrreducibleMap_def _).mp (isIrreducibleMap_id r) X
  intro b
  have hb := hX (embedMap h b)
  have hcomp : compressMap h (embedMap h b) = b := by
    have := congr_arg (fun f : MatMap r r ↦ f b) (compressMap_comp_embedMap h)
    simpa using this
  simpa [hcomp] using hb

/-- Direct Woronowicz proof that `T : M_m → M_r` (`r ≤ m`) is exposed without Proposition 2.1
(Section 4, L735–737). -/
theorem isExposedPositiveMap_compressMap_via_woronowicz {r m : ℕ} (h : r ≤ m) :
    IsExposedPositiveMap (compressMap h) := by
  rw [isExposedPositiveMap_iff_bidualFace_eq_ray]
  have hT_pos : IsPositiveMap (compressMap h) := isPositiveMap_compressMap h
  have hT_mem : compressMap h ∈ positiveMapCone m r := mem_positiveMapCone_iff.mpr hT_pos
  refine ⟨hT_mem, Set.Subset.antisymm ?_ ?_⟩
  · intro ψ hψ
    have hψ_mem : ψ ∈ positiveMapCone m r := (mem_bidualFace_iff.mp hψ).1
    have hψ_pos : IsPositiveMap ψ := mem_positiveMapCone_iff.mp hψ_mem
    have hsub : woronowiczSubspace (compressMap h) ≤ woronowiczSubspace ψ :=
      (mem_bidualFace_iff_woronowiczSubspace_le hT_mem hψ_mem).mp hψ
    have hker : LinearMap.ker (woronowiczHat (compressMap h)) ≤
        LinearMap.ker (woronowiczHat ψ) := by
      by_cases hr2 : 2 ≤ r
      · let K : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ r ≤ k.1
        have hK_card : K.card = m - r := by
          have hcompl : K = Finset.univ \ (Finset.univ.image (Fin.castLE h)) := by
            ext k
            simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
              Finset.mem_image]
            constructor
            · intro hk ⟨j, hj⟩
              have := congr_arg Fin.val hj; simp at this; omega
            · intro hnot
              by_contra hlt
              push Not at hlt
              exact hnot ⟨⟨k.1, hlt⟩, Fin.ext rfl⟩
          rw [hcompl, Finset.card_sdiff, Finset.inter_univ,
            Finset.card_image_of_injective _ (Fin.castLE_injective h),
            Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
        let Z : Submodule ℂ (Matrix (Fin m) (Fin m) ℂ ⊗[ℂ] (Fin r → ℂ)) :=
          Submodule.span ℂ (Set.range fun k : K ↦ (tensorCoordEquiv m r).symm (zetaVecT h k.1))
        have hZ_kerT : Z ≤ LinearMap.ker (woronowiczHat (compressMap h)) := by
          rw [Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          exact (zetaVecT_mem_ker_and_orth h (Finset.mem_filter.mp k.2).2).1
        have hZ_kerψ : Z ≤ LinearMap.ker (woronowiczHat ψ) := by
          rw [Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          exact zetaVecT_mem_ker_of_mem_bidualFace h hψ (Finset.mem_filter.mp k.2).2
        have hdisj : Disjoint (woronowiczSubspace (compressMap h)) Z := by
          rw [Submodule.disjoint_def]
          intro t htN htZ
          have htZ_orth : tensorCoordEquiv m r t ∈
              ((woronowiczSubspace (compressMap h)).map (tensorCoordEquiv m r).toLinearMap)ᗮ := by
            have hle : Z.map (tensorCoordEquiv m r).toLinearMap ≤
                ((woronowiczSubspace (compressMap h)).map (tensorCoordEquiv m r).toLinearMap)ᗮ := by
              rw [Submodule.map_span, Submodule.span_le]
              rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
              simpa using zetaVecT_mem_orthogonal_woronowiczSubspace h k.1
            exact hle ⟨t, htZ, rfl⟩
          have h0 : inner ℂ (tensorCoordEquiv m r t) (tensorCoordEquiv m r t) = 0 :=
            (Submodule.mem_orthogonal _ _).mp htZ_orth _ ⟨t, htN, rfl⟩
          exact (tensorCoordEquiv m r).injective (by rw [map_zero]; exact inner_self_eq_zero.mp h0)
        have hfinZ : Module.finrank ℂ Z = m - r := by
          have hmap : Z.map (tensorCoordEquiv m r).toLinearMap =
              Submodule.span ℂ (Set.range fun k : K ↦ zetaVecT h k.1) := by
            rw [Submodule.map_span]
            congr 1
            ext v
            simp only [Set.mem_image, Set.mem_range]
            constructor
            · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, by simp⟩
            · rintro ⟨k, rfl⟩
              exact ⟨(tensorCoordEquiv m r).symm (zetaVecT h k.1), ⟨k, rfl⟩, by simp⟩
          rw [(Submodule.equivMapOfInjective _ (tensorCoordEquiv m r).injective _).finrank_eq, hmap]
          rw [finrank_span_pairwise_orthogonal' (fun k : K ↦ zetaVecT h k.1)
            (fun k ↦ zetaVecT_ne_zero (by omega) h k.1)
            (fun a b hab ↦ zetaVecT_inner_eq_zero h (fun heq ↦ hab (Subtype.ext heq)))]
          simpa using hK_card
        have hsup_eq : woronowiczSubspace (compressMap h) ⊔ Z =
            LinearMap.ker (woronowiczHat (compressMap h)) := by
          apply Submodule.eq_of_le_of_finrank_eq
          · exact sup_le (woronowiczSubspace_le_ker_woronowiczHat _) hZ_kerT
          · have hadd := Submodule.finrank_sup_add_finrank_inf_eq
              (woronowiczSubspace (compressMap h)) Z
            rw [disjoint_iff.mp hdisj, finrank_bot, add_zero,
              finrank_woronowiczSubspace_compressMap hr2 h, hfinZ] at hadd
            rw [hadd, finrank_ker_woronowiczHat_compressMap h]
            have hm_le : m ≤ m ^ 2 * r := by
              have : 1 ≤ m * r := by nlinarith
              nlinarith
            omega
        rw [← hsup_eq]
        exact sup_le (hsub.trans (woronowiczSubspace_le_ker_woronowiczHat ψ)) hZ_kerψ
      · have hr01 : r = 0 ∨ r = 1 := by omega
        rcases hr01 with rfl | rfl
        · intro t _
          rw [LinearMap.mem_ker]
          ext i
          exact Fin.elim0 i
        · intro t ht
          let v := tensorCoordEquiv m 1 t
          have hv00 : v (⟨0, h⟩, ⟨0, h⟩, 0) = 0 := by
            have hker := congr_fun (LinearMap.mem_ker.mp ht) 0
            rw [woronowiczHat_compressMap_eq_inner_zetaVecT] at hker
            have h0eq : Fin.castLE h (0 : Fin 1) = ⟨0, h⟩ := Fin.ext rfl
            simpa [zetaVecT, v, EuclideanSpace.inner_single_left, h0eq] using hker
          have ht_eq : t = ∑ p : Fin m × Fin m × Fin 1,
              v p • (Matrix.single p.1 p.2.1 (1 : ℂ) ⊗ₜ[ℂ] Pi.single p.2.2 (1 : ℂ)) := by
            apply (tensorCoordEquiv m 1).injective
            ext ⟨x, y, z⟩
            simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
              Pi.smul_apply, smul_eq_mul, tensorCoordEquiv_tmul_apply, Matrix.single,
              Matrix.of_apply, Pi.single_apply, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single x]
            · rw [Finset.sum_eq_single y]
              · rw [Finset.sum_eq_single z]
                · simp [v]
                · intro w _ hw; simp [Ne.symm hw]
                · intro hm; exact (hm (Finset.mem_univ _)).elim
              · intro w _ hw; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hw]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro w _ hw
              exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hw]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          rw [LinearMap.mem_ker, ht_eq, map_sum]
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          rw [map_smul, woronowiczHat_tmul]
          by_cases hp1 : 1 ≤ p.1.1
          · rw [(psi_single_eq_zero_of_ge h hψ hp1 p.2.1).1, Matrix.zero_mulVec, smul_zero]
          · by_cases hp2 : 1 ≤ p.2.1.1
            · rw [(psi_single_eq_zero_of_ge h hψ hp2 p.1).2, Matrix.zero_mulVec, smul_zero]
            · have hx0 : p.1 = ⟨0, h⟩ := Fin.ext (by dsimp; omega)
              have hy0 : p.2.1 = ⟨0, h⟩ := Fin.ext (by dsimp; omega)
              have hz0 : p.2.2 = 0 := Fin.eq_zero p.2.2
              have hp0 : p = (⟨0, h⟩, ⟨0, h⟩, 0) := Prod.ext hx0 (Prod.ext hy0 hz0)
              rw [hp0, hv00, zero_smul]
    exact mem_nonnegRay_of_exists_left_mul hT_pos hψ_pos (isUnitalMap_compressMap h)
      (isIrreducibleMap_compressMap h) (exists_left_mul_of_ker_woronowiczHat_le hker)
  · intro ψ hψ
    rw [mem_nonnegRay_iff] at hψ
    rcases hψ with ⟨t, ht, rfl⟩
    rw [mem_bidualFace_iff]
    refine ⟨?_, fun ϱ hϱ ↦ ?_⟩
    · by_cases ht0 : t = 0
      · rw [ht0, zero_smul]; exact zero_mem_positiveMapCone m r
      · exact (positiveMapCone m r).smul_mem (lt_of_le_of_ne ht (Ne.symm ht0)) hT_mem
    · rw [mem_dualFace_iff] at hϱ
      rw [mapPairing_def, choiMatrix_real_smul, matrixPairing_smul_right,
        ← mapPairing_def, mapPairing_comm, hϱ.2, mul_zero]

end

end

end Papers.arxiv_2301_05788
