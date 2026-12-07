module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads J. Damgaard, "Self-adjointness of a
   simplified Dirac interaction operator without any cutoffs", arXiv:2311.12870 (v4),
   https://arxiv.org/abs/2311.12870. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12870.RadialIntegrals
public import Papers.arxiv_2311_12870.FockSpace
public import Papers.arxiv_2311_12870.SupportBoxes

import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.L1

/-!
# Momentum-Shell Geometry and Orthogonal Sector Decomposition

This module formalizes the Section 7 unit-width radial shell partition $\{X_{n, \mathbf{i}}\}$ of
$(\mathbb{R}^3)^n$, the orthogonal `shellPiece` decomposition in `SectorHilbert n`, the
recoil-shear Tonelli identity for restricted creation terms, and the coordinate-indexed support
shells $E'_{N+1, r}$ and $F_{N+1, r}$ from Mads J. Damgaard, *Self-adjointness of a simplified
Dirac interaction operator without any cutoffs* (`arXiv:2311.12870v4`), proved under standard Lean
axioms.

## Main declarations and source correspondence

* Section 7, lines 1686–1699: `unitShell3`, `shellBox`, `shellPiece`, `summable_norm_shellPiece_sq`,
  `tsum_norm_shellPiece_sq`, `hasSum_shellPiece`.
* Section 7, lines 1881–1920: `shellEAt`, `setFAt`, `pairwise_disjoint_setFAt`, `iUnion_setFAt`,
  `mem_setFAt_iff_removeCoord_compl`, `setFAt_eq_swap_preimage_inter_shellEAt`,
  `indicator_setFAt_aPlusTerm_eq_shellEAt`.
-/

public section

noncomputable section

open MeasureTheory Measure Filter Set Function
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2311_12870

/-! ### 0. Internal $L^2$-`lintegral` and creation-operator Tonelli helpers -/

private theorem ofReal_norm_sq_eq_enorm_sq (z : ℂ) :
    ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ (2 : ℝ) := by
  rw [ENNReal.ofReal_pow (norm_nonneg z), ofReal_norm, ENNReal.rpow_two]

theorem lintegral_ofReal_norm_sq_eq_eLpNorm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) = eLpNorm f 2 μ ^ 2 := by
  have h0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have htop : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  rw [eLpNorm_eq_eLpNorm' h0 htop hf, eLpNorm'_eq_lintegral_eNorm]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero,
    ENNReal.rpow_one]
  refine lintegral_congr fun x ↦ ?_
  exact ofReal_norm_sq_eq_enorm_sq (f x)

private theorem eLpNorm_two_toReal_sq_eq_toReal_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ).toReal := by
  rw [lintegral_ofReal_norm_sq_eq_eLpNorm_sq hf, ENNReal.toReal_pow]

theorem memLp_two_of_lintegral_norm_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : AEStronglyMeasurable f μ) {B : ℝ}
    (hB : (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) ≤ ENNReal.ofReal B) :
    MemLp f 2 μ := by
  have hlt : eLpNorm f 2 μ < ⊤ := by
    have hsq : eLpNorm f 2 μ ^ 2 < ⊤ := by
      rw [← lintegral_ofReal_norm_sq_eq_eLpNorm_sq hf]
      exact hB.trans_lt ENNReal.ofReal_lt_top
    by_contra hge
    rw [not_lt, top_le_iff] at hge
    simp [hge] at hsq
  exact hlt

theorem lp_norm_sq_eq_toReal_lintegral {n : ℕ} (g : SectorHilbert n) :
    ‖g‖ ^ 2 = (∫⁻ x : ConfigSpace n, ENNReal.ofReal (‖g x‖ ^ 2) ∂volume).toReal := by
  rw [Lp.norm_def, eLpNorm_two_toReal_sq_eq_toReal_lintegral (Lp.aestronglyMeasurable g)]

theorem lp_lintegral_ofReal_norm_sq {n : ℕ} (g : SectorHilbert n) :
    (∫⁻ x : ConfigSpace n, ENNReal.ofReal (‖g x‖ ^ 2) ∂volume) = ENNReal.ofReal (‖g‖ ^ 2) := by
  rw [lintegral_ofReal_norm_sq_eq_eLpNorm_sq (Lp.aestronglyMeasurable g), Lp.norm_def,
    ← ENNReal.toReal_pow, ENNReal.ofReal_toReal]
  exact ENNReal.pow_ne_top (Lp.eLpNorm_ne_top g)

theorem lp_norm_sq_eq_integral {n : ℕ} (g : SectorHilbert n) :
    ‖g‖ ^ 2 = ∫ x : ConfigSpace n, ‖g x‖ ^ 2 ∂volume := by
  have hint : Integrable (fun x : ConfigSpace n ↦ ‖g x‖ ^ 2) volume :=
    (Lp.memLp g).integrable_norm_pow two_ne_zero
  rw [lp_norm_sq_eq_toReal_lintegral, ← integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint.aestronglyMeasurable]

/-- Master Tonelli and recoil-shear formula for the squared $L^2$-lintegral of
`(E ×ˢ Set.univ).indicator (aPlusTerm m l h)`. -/
theorem lintegral_norm_sq_indicator_aPlusTerm {m : ℕ} (l : Fin (m + 1))
    {E : Set (PhotonMomenta (m + 1))} (hE : MeasurableSet E)
    {h : ConfigSpace m → ℂ} (hh : AEStronglyMeasurable h volume) :
    (∫⁻ x : ConfigSpace (m + 1),
        ENNReal.ofReal (‖(E ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm m l h) x‖ ^ 2)
        ∂volume) =
      ∫⁻ y : ConfigSpace m,
        ENNReal.ofReal ((m + 1 : ℝ)⁻¹ * ‖h y‖ ^ 2) *
          ∫⁻ q : Vec3,
            {q : Vec3 | insertCoord l q y.1 ∈ E}.indicator
              (fun q : Vec3 ↦ ENNReal.ofReal ‖q‖⁻¹) q ∂volume ∂volume := by
  have hmeas_ind : AEStronglyMeasurable
      ((E ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm m l h)) volume :=
    (AEStronglyMeasurable.aPlusTerm l hh).indicator (hE.prod MeasurableSet.univ)
  have haemeas : AEMeasurable
      (fun x : ConfigSpace (m + 1) ↦
        ENNReal.ofReal (‖(E ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm m l h) x‖ ^ 2))
      volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_pow 2).comp_aestronglyMeasurable hmeas_ind.norm).aemeasurable
  let eShear : ConfigSpace m × Vec3 ≃ᵐ ConfigSpace (m + 1) :=
    { toFun := fun yq ↦ (insertCoord l yq.2 yq.1.1, yq.1.2 - yq.2)
      invFun := fun x ↦ ((removeCoord l x.1, x.2 + x.1 l), x.1 l)
      left_inv := fun ⟨⟨k, p⟩, q⟩ ↦ by simp
      right_inv := fun ⟨k, p⟩ ↦ by simp
      measurable_toFun := (measurePreserving_insertCoord_sub l).measurable
      measurable_invFun := (measurePreserving_removeCoord_add_prod l).measurable }
  rw [← (measurePreserving_insertCoord_sub l).lintegral_comp_emb eShear.measurableEmbedding]
  have hprod_meas : AEMeasurable
      (fun yq : ConfigSpace m × Vec3 ↦
        ENNReal.ofReal
          (‖(E ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm m l h)
              (insertCoord l yq.2 yq.1.1, yq.1.2 - yq.2)‖ ^ 2))
      (volume.prod volume) :=
    haemeas.comp_quasiMeasurePreserving (measurePreserving_insertCoord_sub l).quasiMeasurePreserving
  rw [Measure.volume_eq_prod, lintegral_prod _ hprod_meas]
  refine lintegral_congr fun y ↦ ?_
  let S : Set Vec3 := {q : Vec3 | insertCoord l q y.1 ∈ E}
  have hpoint : (fun q : Vec3 ↦
      ENNReal.ofReal
        (‖(E ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm m l h)
            (insertCoord l q y.1, y.2 - q)‖ ^ 2)) =
      fun q : Vec3 ↦
        ENNReal.ofReal ((m + 1 : ℝ)⁻¹ * ‖h y‖ ^ 2) *
          S.indicator (fun q : Vec3 ↦ ENNReal.ofReal ‖q‖⁻¹) q := by
    ext q
    by_cases hq : q ∈ S
    · have hxmem : (insertCoord l q y.1, y.2 - q) ∈ E ×ˢ (Set.univ : Set Vec3) := ⟨hq, trivial⟩
      rw [Set.indicator_of_mem hxmem, Set.indicator_of_mem hq, aPlusTerm_apply]
      simp only [insertCoord_apply_self, removeCoord_insertCoord_self, sub_add_cancel]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
        mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (norm_nonneg q), mul_inv,
        ← ENNReal.ofReal_mul (by positivity)]
      ring_nf
    · have hxmem : (insertCoord l q y.1, y.2 - q) ∉ E ×ˢ (Set.univ : Set Vec3) :=
        fun hm ↦ hq hm.1
      rw [Set.indicator_of_notMem hxmem, Set.indicator_of_notMem hq]
      simp
  have hslice_meas : MeasurableSet S := by
    have hm : Measurable (fun q : Vec3 ↦ insertCoord l q y.1) := by
      simp only [insertCoord_def]
      fun_prop
    exact hE.preimage hm
  have hind_meas : Measurable (S.indicator (fun q : Vec3 ↦ ENNReal.ofReal ‖q‖⁻¹)) :=
    (by fun_prop : Measurable (fun q : Vec3 ↦ ENNReal.ofReal ‖q‖⁻¹)).indicator hslice_meas
  rw [hpoint, lintegral_const_mul _ hind_meas]

/-! ### 1. Unit-width radial shell partition and orthogonal sector decomposition -/

/-- The `m`-th unit-width radial shell `B_{m+1,3} \ B_{m,3}` in `ℝ³`. -/
def unitShell3 (m : ℕ) : Set Vec3 :=
  annulus3 (m : ℝ) ((m : ℝ) + 1)

theorem unitShell3_def (m : ℕ) : unitShell3 m = annulus3 (m : ℝ) ((m : ℝ) + 1) := by
  rfl

@[simp, grind =]
theorem mem_unitShell3_iff (m : ℕ) (k : Vec3) :
    k ∈ unitShell3 m ↔ ‖k‖ < (m : ℝ) + 1 ∧ (m : ℝ) ≤ ‖k‖ := by
  simp [unitShell3]

theorem measurableSet_unitShell3 (m : ℕ) : MeasurableSet (unitShell3 m) :=
  measurableSet_annulus3 (m : ℝ) ((m : ℝ) + 1)

theorem disjoint_unitShell3 {m₁ m₂ : ℕ} (h : m₁ ≠ m₂) :
    Disjoint (unitShell3 m₁) (unitShell3 m₂) := by
  rw [Set.disjoint_left]
  intro k hk₁ hk₂
  rw [mem_unitShell3_iff] at hk₁ hk₂
  have h1 : (m₁ : ℝ) < (m₂ : ℝ) + 1 := hk₁.2.trans_lt hk₂.1
  have h2 : (m₂ : ℝ) < (m₁ : ℝ) + 1 := hk₂.2.trans_lt hk₁.1
  have hn1 : m₁ < m₂ + 1 := by exact_mod_cast h1
  have hn2 : m₂ < m₁ + 1 := by exact_mod_cast h2
  omega

theorem mem_unitShell3_floor (k : Vec3) : k ∈ unitShell3 ⌊‖k‖⌋₊ :=
  (mem_unitShell3_iff _ _).mpr ⟨Nat.lt_floor_add_one ‖k‖, Nat.floor_le (norm_nonneg k)⟩

/-- The `n`-photon unit-shell box `X_{n, i} = ∏_{j=1}^n (B_{i_j+1,3} \ B_{i_j,3})`. -/
def shellBox (n : ℕ) (i : Fin n → ℕ) : Set (PhotonMomenta n) :=
  {k | ∀ j : Fin n, k j ∈ unitShell3 (i j)}

theorem shellBox_def (n : ℕ) (i : Fin n → ℕ) :
    shellBox n i = {k | ∀ j : Fin n, k j ∈ unitShell3 (i j)} := by
  rfl

@[simp, grind =]
theorem mem_shellBox_iff (n : ℕ) (i : Fin n → ℕ) (k : PhotonMomenta n) :
    k ∈ shellBox n i ↔ ∀ j : Fin n, k j ∈ unitShell3 (i j) :=
  Iff.rfl

theorem measurableSet_shellBox (n : ℕ) (i : Fin n → ℕ) : MeasurableSet (shellBox n i) := by
  have heq : shellBox n i = ⋂ j : Fin n, (fun k : PhotonMomenta n ↦ k j) ⁻¹' unitShell3 (i j) := by
    ext k
    simp [shellBox]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    (measurableSet_unitShell3 (i j)).preimage (continuous_apply j).measurable

theorem disjoint_shellBox_of_ne {n : ℕ} {i₁ i₂ : Fin n → ℕ} (h : i₁ ≠ i₂) :
    Disjoint (shellBox n i₁) (shellBox n i₂) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  rw [Set.disjoint_left]
  intro k hk₁ hk₂
  exact Set.disjoint_left.mp (disjoint_unitShell3 hj) (hk₁ j) (hk₂ j)

theorem pairwise_disjoint_shellBox (n : ℕ) :
    Pairwise (fun i₁ i₂ : Fin n → ℕ ↦ Disjoint (shellBox n i₁) (shellBox n i₂)) :=
  fun _ _ h ↦ disjoint_shellBox_of_ne h

theorem mem_shellBox_floor (n : ℕ) (k : PhotonMomenta n) :
    k ∈ shellBox n (fun j ↦ ⌊‖k j‖⌋₊) :=
  fun j ↦ mem_unitShell3_floor (k j)

theorem eq_floor_of_mem_shellBox {n : ℕ} {i : Fin n → ℕ} {k : PhotonMomenta n}
    (hk : k ∈ shellBox n i) : i = fun j ↦ ⌊‖k j‖⌋₊ := by
  funext j
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_unitShell3 hne) (hk j) (mem_unitShell3_floor (k j))

@[simp]
theorem iUnion_shellBox (n : ℕ) : (⋃ i : Fin n → ℕ, shellBox n i) = Set.univ := by
  ext k
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨fun j ↦ ⌊‖k j‖⌋₊, mem_shellBox_floor n k⟩

private theorem one_le_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ j ∈ s, (1 : ℝ) ≤ f j) : (1 : ℝ) ≤ ∏ j ∈ s, f j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons]
    have h1 : (1 : ℝ) ≤ f a := hf a (Finset.mem_cons_self a s)
    have h2 : (1 : ℝ) ≤ ∏ j ∈ s, f j := ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    nlinarith

private theorem prod_le_prod_finset {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ j ∈ s, 0 ≤ f j) (hfg : ∀ j ∈ s, f j ≤ g j) :
    (∏ j ∈ s, f j) ≤ ∏ j ∈ s, g j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hfa : 0 ≤ f a := hf a (Finset.mem_cons_self a s)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_cons_self a s))
    have hp : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg fun j hj ↦
      hf j (Finset.mem_cons_of_mem hj)
    exact mul_le_mul (hfg a (Finset.mem_cons_self a s))
      (ih (fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))
        (fun j hj ↦ hfg j (Finset.mem_cons_of_mem hj))) hp hga

/-- The discrete weight `pWeightNat n i` is bounded below by `exp(n + 1)`. -/
theorem exp_le_pWeightNat (n : ℕ) (i : Fin n → ℕ) :
    Real.exp ((n + 1 : ℕ) : ℝ) ≤ pWeightNat n i := by
  rw [pWeightNat_apply]
  refine le_mul_of_one_le_right (Real.exp_pos _).le ?_
  exact one_le_prod_finset Finset.univ _ fun j _ ↦ by nlinarith [sq_nonneg (i j : ℝ)]

/-- The discrete weight `pWeightNat n i` is strictly positive. -/
theorem pWeightNat_pos (n : ℕ) (i : Fin n → ℕ) : 0 < pWeightNat n i :=
  (Real.exp_pos _).trans_le (exp_le_pWeightNat n i)

/-- For every `n : ℕ` and `i : Fin n → ℕ`, `log 2 ≤ pWeightNat n i`. -/
theorem log_two_le_pWeightNat (n : ℕ) (i : Fin n → ℕ) : Real.log 2 ≤ pWeightNat n i := by
  have hlog : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp : (1 : ℝ) ≤ Real.exp ((n + 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
    linarith [Real.add_one_le_exp ((n + 1 : ℕ) : ℝ)]
  exact (hlog.trans hexp).trans (exp_le_pWeightNat n i)

/-- On `shellBox n i`, the continuous weight `pWeight n k` dominates `pWeightNat n i`. -/
theorem pWeightNat_le_pWeight_of_mem_shellBox {n : ℕ} {i : Fin n → ℕ} {k : PhotonMomenta n}
    (hk : k ∈ shellBox n i) : pWeightNat n i ≤ pWeight n k := by
  rw [pWeightNat_apply, pWeight_apply]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine prod_le_prod_finset Finset.univ _ _ (fun j _ ↦ by positivity) fun j _ ↦ ?_
  have hj : (i j : ℝ) ≤ ‖k j‖ := ((mem_unitShell3_iff (i j) (k j)).mp (hk j)).2
  have h0 : (0 : ℝ) ≤ (i j : ℝ) := Nat.cast_nonneg _
  gcongr

theorem pWeight_le_pWeightNat_succ_of_mem_shellBox {n : ℕ} {i : Fin n → ℕ}
    {k : PhotonMomenta n} (hk : k ∈ shellBox n i) :
    pWeight n k ≤ pWeightNat n (fun j ↦ i j + 1) := by
  rw [pWeight_apply, pWeightNat_apply]
  refine mul_le_mul_of_nonneg_left
    (prod_le_prod_finset Finset.univ _ _ (fun _ _ ↦ by positivity) fun j _ ↦ ?_) (Real.exp_pos _).le
  have hj : ‖k j‖ < (i j : ℝ) + 1 := ((mem_unitShell3_iff (i j) (k j)).mp (hk j)).1
  have hcast : ((i j + 1 : ℕ) : ℝ) = (i j : ℝ) + 1 := by push_cast; ring
  rw [hcast]; have := norm_nonneg (k j); gcongr

/-- The `i`-th unit-shell sector component `ψ_{n, i} = 1_{X_{n, i} × ℝ³} ψ_n` in
`SectorHilbert n`. -/
def shellPiece (n : ℕ) (i : Fin n → ℕ) (g : SectorHilbert n) : SectorHilbert n :=
  (MemLp.indicator ((measurableSet_shellBox n i).prod MeasurableSet.univ).nullMeasurableSet
    (Lp.memLp g)).toLp ((shellBox n i ×ˢ Set.univ).indicator g)

theorem shellPiece_def (n : ℕ) (i : Fin n → ℕ) (g : SectorHilbert n) :
    shellPiece n i g =
      (MemLp.indicator ((measurableSet_shellBox n i).prod MeasurableSet.univ).nullMeasurableSet
        (Lp.memLp g)).toLp ((shellBox n i ×ˢ Set.univ).indicator g) := by
  rfl

theorem coeFn_shellPiece (n : ℕ) (i : Fin n → ℕ) (g : SectorHilbert n) :
    shellPiece n i g =ᵐ[volume] (shellBox n i ×ˢ Set.univ).indicator g :=
  MemLp.coeFn_toLp _

theorem mem_shellBox_of_shellPiece_ne_zero {n : ℕ} {i : Fin n → ℕ} {g : SectorHilbert n}
    {y : ConfigSpace n}
    (hy : shellPiece n i g y = (shellBox n i ×ˢ (Set.univ : Set Vec3)).indicator g y)
    (hne : shellPiece n i g y ≠ 0) : y.1 ∈ shellBox n i := by
  by_contra hnot
  have hmem : y ∉ shellBox n i ×ˢ (Set.univ : Set Vec3) := fun hm ↦ hnot hm.1
  exact hne (hy.trans (Set.indicator_of_notMem hmem _))

theorem norm_shellPiece_le (n : ℕ) (i : Fin n → ℕ) (g : SectorHilbert n) :
    ‖shellPiece n i g‖ ≤ ‖g‖ := by
  rw [shellPiece_def, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g)
    (eLpNorm_indicator_le g
      ((measurableSet_shellBox n i).prod MeasurableSet.univ).nullMeasurableSet)

theorem inner_shellPiece_eq_zero_of_ne {n : ℕ} {i₁ i₂ : Fin n → ℕ} (h : i₁ ≠ i₂)
    (g : SectorHilbert n) :
    inner ℂ (shellPiece n i₁ g) (shellPiece n i₂ g) = 0 := by
  rw [sector_inner_eq_integral]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_shellPiece n i₁ g, coeFn_shellPiece n i₂ g] with x hx₁ hx₂
  rw [hx₁, hx₂, Pi.zero_apply]
  by_cases h1 : x ∈ shellBox n i₁ ×ˢ (Set.univ : Set Vec3)
  · have h2 : x ∉ shellBox n i₂ ×ˢ (Set.univ : Set Vec3) :=
      fun hm ↦ Set.disjoint_left.mp (disjoint_shellBox_of_ne h) h1.1 hm.1
    simp [Set.indicator_of_notMem h2]
  · simp [Set.indicator_of_notMem h1]

private theorem lintegral_shellPiece_norm_sq (n : ℕ) (i : Fin n → ℕ) (g : SectorHilbert n) :
    (∫⁻ x : ConfigSpace n, ENNReal.ofReal (‖shellPiece n i g x‖ ^ 2) ∂volume) =
      ∫⁻ x in shellBox n i ×ˢ (Set.univ : Set Vec3),
        ENNReal.ofReal (‖g x‖ ^ 2) ∂volume := by
  have hm : MeasurableSet (shellBox n i ×ˢ (Set.univ : Set Vec3)) :=
    (measurableSet_shellBox n i).prod MeasurableSet.univ
  rw [← lintegral_indicator hm]
  refine lintegral_congr_ae ?_
  filter_upwards [coeFn_shellPiece n i g] with x hx
  rw [hx]
  by_cases hxs : x ∈ shellBox n i ×ˢ (Set.univ : Set Vec3) <;> simp [hxs]

/-- The squared norms of `shellPiece n i g` are summable over `i : Fin n → ℕ`. -/
theorem summable_norm_shellPiece_sq (n : ℕ) (g : SectorHilbert n) :
    Summable (fun i : Fin n → ℕ ↦ ‖shellPiece n i g‖ ^ 2) := by
  have hm : ∀ i : Fin n → ℕ, MeasurableSet (shellBox n i ×ˢ (Set.univ : Set Vec3)) :=
    fun i ↦ (measurableSet_shellBox n i).prod MeasurableSet.univ
  have hdisj : Pairwise (fun i₁ i₂ : Fin n → ℕ ↦
      Disjoint (shellBox n i₁ ×ˢ (Set.univ : Set Vec3))
        (shellBox n i₂ ×ˢ (Set.univ : Set Vec3))) :=
    fun _ _ h ↦ (disjoint_shellBox_of_ne h).set_prod_left _ _
  have htsum : (∑' i : Fin n → ℕ,
      ∫⁻ x in shellBox n i ×ˢ (Set.univ : Set Vec3), ENNReal.ofReal (‖g x‖ ^ 2) ∂volume) =
      ENNReal.ofReal (‖g‖ ^ 2) := by
    rw [← lintegral_iUnion hm hdisj]
    have huniv : (⋃ i : Fin n → ℕ, shellBox n i ×ˢ (Set.univ : Set Vec3)) = Set.univ := by
      ext x
      simp only [mem_iUnion, mem_prod, mem_univ, and_true, iff_true]
      exact ⟨_, mem_shellBox_floor n x.1⟩
    rw [huniv, Measure.restrict_univ, lp_lintegral_ofReal_norm_sq]
  have hne_top : (∑' i : Fin n → ℕ,
      ENNReal.ofReal (‖shellPiece n i g‖ ^ 2)) ≠ ⊤ := by
    have heq : (fun i : Fin n → ℕ ↦ ENNReal.ofReal (‖shellPiece n i g‖ ^ 2)) =
        fun i : Fin n → ℕ ↦
          ∫⁻ x in shellBox n i ×ˢ (Set.univ : Set Vec3),
            ENNReal.ofReal (‖g x‖ ^ 2) ∂volume := by
      funext i
      rw [← lp_lintegral_ofReal_norm_sq (shellPiece n i g), lintegral_shellPiece_norm_sq]
    rw [heq, htsum]
    exact ENNReal.ofReal_ne_top
  exact ENNReal.summable_toReal hne_top |>.congr fun i ↦
    ENNReal.toReal_ofReal (sq_nonneg _)

/-- Parseval identity for the unit-shell decomposition:
`∑' i, ‖shellPiece n i g‖ ^ 2 = ‖g‖ ^ 2`. -/
theorem tsum_norm_shellPiece_sq (n : ℕ) (g : SectorHilbert n) :
    (∑' i : Fin n → ℕ, ‖shellPiece n i g‖ ^ 2) = ‖g‖ ^ 2 := by
  have hm : ∀ i : Fin n → ℕ, MeasurableSet (shellBox n i ×ˢ (Set.univ : Set Vec3)) :=
    fun i ↦ (measurableSet_shellBox n i).prod MeasurableSet.univ
  have hdisj : Pairwise (fun i₁ i₂ : Fin n → ℕ ↦
      Disjoint (shellBox n i₁ ×ˢ (Set.univ : Set Vec3))
        (shellBox n i₂ ×ˢ (Set.univ : Set Vec3))) :=
    fun _ _ h ↦ (disjoint_shellBox_of_ne h).set_prod_left _ _
  have htsum : (∑' i : Fin n → ℕ,
      ∫⁻ x in shellBox n i ×ˢ (Set.univ : Set Vec3), ENNReal.ofReal (‖g x‖ ^ 2) ∂volume) =
      ENNReal.ofReal (‖g‖ ^ 2) := by
    rw [← lintegral_iUnion hm hdisj]
    have huniv : (⋃ i : Fin n → ℕ, shellBox n i ×ˢ (Set.univ : Set Vec3)) = Set.univ := by
      ext x
      simp only [mem_iUnion, mem_prod, mem_univ, and_true, iff_true]
      exact ⟨_, mem_shellBox_floor n x.1⟩
    rw [huniv, Measure.restrict_univ, lp_lintegral_ofReal_norm_sq]
  have heq : (fun i : Fin n → ℕ ↦ ‖shellPiece n i g‖ ^ 2) =
      fun i : Fin n → ℕ ↦
        (∫⁻ x in shellBox n i ×ˢ (Set.univ : Set Vec3),
          ENNReal.ofReal (‖g x‖ ^ 2) ∂volume).toReal := by
    funext i
    rw [lp_norm_sq_eq_toReal_lintegral, lintegral_shellPiece_norm_sq]
  rw [heq, ← ENNReal.tsum_toReal_eq]
  · rw [htsum, ENNReal.toReal_ofReal (sq_nonneg _)]
  · intro i
    rw [← lintegral_shellPiece_norm_sq, lp_lintegral_ofReal_norm_sq]
    exact ENNReal.ofReal_ne_top

private theorem coeFn_finsetSum_lp {n : ℕ} {ι : Type*} (s : Finset ι)
    (v : ι → SectorHilbert n) :
    ((∑ a ∈ s, v a : SectorHilbert n) : ConfigSpace n → ℂ) =ᵐ[volume]
      fun x ↦ ∑ a ∈ s, v a x := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (ConfigSpace n))] with x hx
    exact hx
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    filter_upwards [Lp.coeFn_add (v a) (∑ b ∈ s, v b), ih] with x hadd hs
    rw [hadd, Pi.add_apply, hs]

/-- Unconditional Hilbert-space decomposition `g = ∑' i, shellPiece n i g` in `SectorHilbert n`. -/
theorem hasSum_shellPiece (n : ℕ) (g : SectorHilbert n) :
    HasSum (fun i : Fin n → ℕ ↦ shellPiece n i g) g := by
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  have hhas : HasSum (fun i : Fin n → ℕ ↦ ‖shellPiece n i g‖ ^ 2) (‖g‖ ^ 2) := by
    rw [← tsum_norm_shellPiece_sq n g]
    exact (summable_norm_shellPiece_sq n g).hasSum
  rw [HasSum, Metric.tendsto_nhds] at hhas
  filter_upwards [hhas (ε ^ 2) (sq_pos_of_pos hε)] with s hs
  rw [Real.dist_eq] at hs
  rw [dist_eq_norm]
  have hrem_sq : ‖(∑ i ∈ s, shellPiece n i g) - g‖ ^ 2 =
      ‖g‖ ^ 2 - ∑ i ∈ s, ‖shellPiece n i g‖ ^ 2 := by
    let U : Set (ConfigSpace n) := ⋃ i ∈ s, shellBox n i ×ˢ (Set.univ : Set Vec3)
    have hsum_ae : ((∑ i ∈ s, shellPiece n i g : SectorHilbert n) : ConfigSpace n → ℂ) =ᵐ[volume]
        U.indicator g := by
      filter_upwards [coeFn_finsetSum_lp s (fun i ↦ shellPiece n i g),
        eventually_all_finset s |>.mpr fun i _ ↦ coeFn_shellPiece n i g] with x hsum hi
      rw [hsum]
      by_cases hxU : x ∈ U
      · have hxU_mem : x ∈ U := hxU
        simp only [U, mem_iUnion, exists_prop] at hxU
        obtain ⟨i₀, hi₀s, hxi₀⟩ := hxU
        rw [Set.indicator_of_mem hxU_mem, Finset.sum_eq_single i₀]
        · rw [hi i₀ hi₀s, Set.indicator_of_mem hxi₀]
        · intro j hjs hne
          have hxj : x ∉ shellBox n j ×ˢ (Set.univ : Set Vec3) :=
            fun hm ↦ Set.disjoint_left.mp (disjoint_shellBox_of_ne hne) hm.1 hxi₀.1
          rw [hi j hjs, Set.indicator_of_notMem hxj]
        · intro hnot
          exact False.elim (hnot hi₀s)
      · rw [Set.indicator_of_notMem hxU]
        refine Finset.sum_eq_zero fun j hjs ↦ ?_
        have hxj : x ∉ shellBox n j ×ˢ (Set.univ : Set Vec3) :=
          fun hm ↦ hxU (mem_biUnion hjs hm)
        rw [hi j hjs, Set.indicator_of_notMem hxj]
    have hdiff_ae :
        (((∑ i ∈ s, shellPiece n i g) - g : SectorHilbert n) : ConfigSpace n → ℂ) =ᵐ[volume]
          fun x ↦ U.indicator g x - g x := by
      filter_upwards [Lp.coeFn_sub (∑ i ∈ s, shellPiece n i g) g, hsum_ae] with x hsub hsum
      rw [hsub, Pi.sub_apply, hsum]
    have hint_g : Integrable (fun x : ConfigSpace n ↦ ‖g x‖ ^ 2) volume :=
      (Lp.memLp g).integrable_norm_pow two_ne_zero
    have hU_meas : MeasurableSet U :=
      MeasurableSet.biUnion s.countable_toSet fun i _ ↦
        (measurableSet_shellBox n i).prod MeasurableSet.univ
    have h1 : ‖(∑ i ∈ s, shellPiece n i g) - g‖ ^ 2 =
        ∫ x : ConfigSpace n, Uᶜ.indicator (fun x ↦ ‖g x‖ ^ 2) x ∂volume := by
      rw [lp_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hdiff_ae] with x hx
      rw [hx]
      by_cases hxU : x ∈ U <;> simp [hxU]
    have h2 : ∑ i ∈ s, ‖shellPiece n i g‖ ^ 2 =
        ∫ x : ConfigSpace n, U.indicator (fun x ↦ ‖g x‖ ^ 2) x ∂volume := by
      have hpyth : ∀ i ∈ s, ‖shellPiece n i g‖ ^ 2 =
          ∫ x in shellBox n i ×ˢ (Set.univ : Set Vec3), ‖g x‖ ^ 2 ∂volume := by
        intro i _
        rw [lp_norm_sq_eq_toReal_lintegral, lintegral_shellPiece_norm_sq,
          ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            hint_g.integrableOn.aestronglyMeasurable]
      rw [Finset.sum_congr rfl hpyth, MeasureTheory.integral_indicator hU_meas,
        ← integral_biUnion_finset s
          (fun i _ ↦ (measurableSet_shellBox n i).prod MeasurableSet.univ)
          (fun i _ j _ h ↦ (disjoint_shellBox_of_ne h).set_prod_left _ _)
          (fun i _ ↦ hint_g.integrableOn)]
    have hsplit : ‖g‖ ^ 2 =
        (∫ x : ConfigSpace n, U.indicator (fun x ↦ ‖g x‖ ^ 2) x ∂volume) +
          ∫ x : ConfigSpace n, Uᶜ.indicator (fun x ↦ ‖g x‖ ^ 2) x ∂volume := by
      rw [lp_norm_sq_eq_integral, ← integral_add (hint_g.indicator hU_meas)
        (hint_g.indicator hU_meas.compl)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hxU : x ∈ U <;> simp [hxU]
    linarith
  have hnonneg : 0 ≤ ‖g‖ ^ 2 - ∑ i ∈ s, ‖shellPiece n i g‖ ^ 2 := by
    rw [← hrem_sq]
    exact sq_nonneg _
  have hlt : ‖(∑ i ∈ s, shellPiece n i g) - g‖ ^ 2 < ε ^ 2 := by
    rw [hrem_sq]
    have : |∑ i ∈ s, ‖shellPiece n i g‖ ^ 2 - ‖g‖ ^ 2| =
        ‖g‖ ^ 2 - ∑ i ∈ s, ‖shellPiece n i g‖ ^ 2 := by
      rw [abs_sub_comm, abs_of_nonneg hnonneg]
    linarith
  nlinarith [norm_nonneg ((∑ i ∈ s, shellPiece n i g) - g)]

/-! ### 2. Coordinate-indexed shells $E'_{N+1, r}$ and $F_{N+1, r}$ -/

private def succAboveSubtypeEquivShell {n : ℕ} (i : Fin (n + 1)) :
    Fin n ≃ {x : Fin (n + 1) // x ≠ i} :=
  Equiv.ofBijective
    (fun j : Fin n ↦ ⟨i.succAbove j, i.succAbove_ne j⟩)
    ⟨fun _ _ h ↦ Fin.succAbove_right_injective (Subtype.ext_iff.mp h),
      fun ⟨_, hx⟩ ↦ let ⟨j, hj⟩ := Fin.exists_succAbove_eq hx; ⟨j, Subtype.ext hj⟩⟩

private theorem exists_perm_removeCoord_permCoord_shell {n : ℕ}
    (τ : Equiv.Perm (Fin (n + 1))) (r : Fin (n + 1)) :
    ∃ e : Equiv.Perm (Fin n), ∀ k : PhotonMomenta (n + 1),
      removeCoord r (permCoord τ k) = permCoord e (removeCoord (τ r) k) := by
  let τSub : {x : Fin (n + 1) // x ≠ r} ≃ {y : Fin (n + 1) // y ≠ τ r} :=
    { toFun := fun x ↦ ⟨τ x.1, τ.injective.ne x.2⟩
      invFun := fun y ↦ ⟨τ.symm y.1, fun h ↦ y.2 (by simp [← h])⟩
      left_inv := fun x ↦ Subtype.ext (τ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (τ.apply_symm_apply y.1) }
  let e : Equiv.Perm (Fin n) :=
    (succAboveSubtypeEquivShell r).trans (τSub.trans (succAboveSubtypeEquivShell (τ r)).symm)
  refine ⟨e, fun k ↦ funext fun j ↦ ?_⟩
  have hj : (τ r).succAbove (e j) = τ (r.succAbove j) := by
    change ((succAboveSubtypeEquivShell (τ r)
      ((succAboveSubtypeEquivShell (τ r)).symm (τSub (succAboveSubtypeEquivShell r j)))) :
        Fin (n + 1)) = τ (r.succAbove j)
    rw [Equiv.apply_symm_apply]; rfl
  simp only [removeCoord_apply, permCoord_apply, hj]

/-- The coordinate-indexed shell $E'_{N+1, r} = \{k \mid (k_1, \dots, \widehat{k_r}, \dots,
k_{N+1}, k_r) \in E_{N+1}\} \subseteq (\mathbb{R}^3)^{N+1}$. -/
def shellEAt (N : ℕ) (r : Fin (N + 1)) : Set (PhotonMomenta (N + 1)) :=
  {k | insertCoord (Fin.last N) (k r) (removeCoord r k) ∈ shellE N}

theorem shellEAt_def (N : ℕ) (r : Fin (N + 1)) :
    shellEAt N r = {k | insertCoord (Fin.last N) (k r) (removeCoord r k) ∈ shellE N} := by
  rfl

@[simp, grind =]
theorem mem_shellEAt_iff (N : ℕ) (r : Fin (N + 1)) (k : PhotonMomenta (N + 1)) :
    k ∈ shellEAt N r ↔
      Real.exp (pWeight N (removeCoord r k) / 2) < ‖k r‖ ∧
        ‖k r‖ < Real.exp (pWeight N (removeCoord r k)) := by
  rw [shellEAt_def, Set.mem_ofPred_eq, mem_shellE_iff, ← removeCoord_last,
    removeCoord_insertCoord_self, insertCoord_apply_self]

theorem mem_shellEAt_iff_permCoord_swap (N : ℕ) (r : Fin (N + 1)) (k : PhotonMomenta (N + 1)) :
    k ∈ shellEAt N r ↔ permCoord (Equiv.swap r (Fin.last N)) k ∈ shellE N := by
  obtain ⟨e, he⟩ := exists_perm_removeCoord_permCoord_shell (Equiv.swap r (Fin.last N)) (Fin.last N)
  have hinit : Fin.init (permCoord (Equiv.swap r (Fin.last N)) k) =
      permCoord e (removeCoord r k) := by
    rw [← removeCoord_last, he k, Equiv.swap_apply_right]
  rw [mem_shellEAt_iff, mem_shellE_iff, hinit, pWeight_permCoord, permCoord_apply,
    Equiv.swap_apply_right]

theorem insertCoord_mem_shellEAt_iff (N : ℕ) (r : Fin (N + 1)) (q : Vec3) (k : PhotonMomenta N) :
    insertCoord r q k ∈ shellEAt N r ↔
      q ∈ shellIoo3 (Real.exp (pWeight N k / 2)) (Real.exp (pWeight N k)) := by
  simp [mem_shellEAt_iff, mem_shellIoo3_iff]

/-- The coordinate-indexed support subset $F_{N+1, r} = F_{N+1} \cap E'_{N+1, r}$. -/
def setFAt (N : ℕ) (r : Fin (N + 1)) : Set (PhotonMomenta (N + 1)) :=
  setF (N + 1) ∩ shellEAt N r

theorem setFAt_def (N : ℕ) (r : Fin (N + 1)) :
    setFAt N r = setF (N + 1) ∩ shellEAt N r := by
  rfl

@[simp, grind =]
theorem mem_setFAt_iff (N : ℕ) (r : Fin (N + 1)) (k : PhotonMomenta (N + 1)) :
    k ∈ setFAt N r ↔ k ∈ setF (N + 1) ∧ k ∈ shellEAt N r :=
  Iff.rfl

theorem measurableSet_shellEAt (N : ℕ) (r : Fin (N + 1)) : MeasurableSet (shellEAt N r) := by
  have heq : shellEAt N r = permCoord (Equiv.swap r (Fin.last N)) ⁻¹' shellE N := by
    ext k; exact mem_shellEAt_iff_permCoord_swap N r k
  rw [heq]
  exact (measurePreserving_permCoord _).measurable (MeasurableSet.shellE N)

theorem measurableSet_setFAt (N : ℕ) (r : Fin (N + 1)) : MeasurableSet (setFAt N r) :=
  (MeasurableSet.setF (N + 1)).inter (measurableSet_shellEAt N r)

/-- On $E'_{N+1, r}$, the $r$-th photon momentum strictly dominates all other coordinates in
norm. -/
theorem norm_lt_of_mem_shellEAt {N : ℕ} {r s : Fin (N + 1)} {k : PhotonMomenta (N + 1)}
    (hk : k ∈ shellEAt N r) (hs : s ≠ r) : ‖k s‖ < ‖k r‖ := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hs
  have hlt := norm_lt_exp_pWeight_div_two N (removeCoord r k) j
  rw [removeCoord_apply] at hlt
  exact hlt.trans ((mem_shellEAt_iff N r k).mp hk).1

theorem disjoint_shellEAt_of_ne {N : ℕ} {r₁ r₂ : Fin (N + 1)} (h : r₁ ≠ r₂) :
    Disjoint (shellEAt N r₁) (shellEAt N r₂) := by
  rw [Set.disjoint_left]
  intro k hk₁ hk₂
  exact (norm_lt_of_mem_shellEAt hk₁ h.symm).not_gt (norm_lt_of_mem_shellEAt hk₂ h)

theorem pairwise_disjoint_shellEAt (N : ℕ) :
    Pairwise (fun r₁ r₂ : Fin (N + 1) ↦ Disjoint (shellEAt N r₁) (shellEAt N r₂)) :=
  fun _ _ h ↦ disjoint_shellEAt_of_ne h

theorem disjoint_setFAt_of_ne {N : ℕ} {r₁ r₂ : Fin (N + 1)} (h : r₁ ≠ r₂) :
    Disjoint (setFAt N r₁) (setFAt N r₂) :=
  (disjoint_shellEAt_of_ne h).mono inter_subset_right inter_subset_right

theorem pairwise_disjoint_setFAt (N : ℕ) :
    Pairwise (fun r₁ r₂ : Fin (N + 1) ↦ Disjoint (setFAt N r₁) (setFAt N r₂)) :=
  fun _ _ h ↦ disjoint_setFAt_of_ne h

/-- The subsets $F_{N+1, r}$ partition $F_{N+1}$. -/
@[simp]
theorem iUnion_setFAt (N : ℕ) : (⋃ r : Fin (N + 1), setFAt N r) = setF (N + 1) := by
  ext k
  simp only [mem_iUnion, mem_setFAt_iff]
  refine ⟨fun ⟨_, hkF, _⟩ ↦ hkF, fun hkF ↦ ?_⟩
  cases N with
  | zero =>
    rw [setF_one] at hkF
    exact False.elim hkF
  | succ m =>
    have hkF' := hkF
    rw [setF_add_two, mem_symmetrizeSet_iff] at hkF'
    obtain ⟨σ, _, hσE⟩ := hkF'
    let r := σ (Fin.last (m + 1))
    obtain ⟨e, he⟩ := exists_perm_removeCoord_permCoord_shell σ (Fin.last (m + 1))
    refine ⟨r, hkF, (mem_shellEAt_iff (m + 1) r k).mpr ?_⟩
    have hinit : Fin.init (permCoord σ k) = permCoord e (removeCoord r k) := by
      rw [← removeCoord_last, he k]
    rw [mem_shellE_iff, hinit, pWeight_permCoord, permCoord_apply] at hσE
    exact hσE

/-- Characterization of $F_{N+1, r}$ via coordinate deletion for $N \ge 1$. -/
theorem mem_setFAt_iff_removeCoord_compl {N : ℕ} (hN : 1 ≤ N) (r : Fin (N + 1))
    (k : PhotonMomenta (N + 1)) :
    k ∈ setFAt N r ↔ removeCoord r k ∈ (setF N)ᶜ ∧ k ∈ shellEAt N r := by
  refine ⟨fun ⟨hkF, hkE⟩ ↦ ⟨removeCoord_notMem_setF_of_mem_setF hkF r, hkE⟩, fun ⟨hrem, hkE⟩ ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  refine ⟨?_, hkE⟩
  rw [setF_add_two, mem_symmetrizeSet_iff]
  let σ := Equiv.swap r (Fin.last (m + 1))
  obtain ⟨e, he⟩ := exists_perm_removeCoord_permCoord_shell σ (Fin.last (m + 1))
  refine ⟨σ, ?_, (mem_shellEAt_iff_permCoord_swap (m + 1) r k).mp hkE⟩
  rw [mem_extendPhotonSet, ← removeCoord_last, he k]
  have hswap : σ (Fin.last (m + 1)) = r := Equiv.swap_apply_right r (Fin.last (m + 1))
  rw [hswap, mem_compl_iff, mem_setF_permCoord]
  exact hrem

/-- Swap-preimage identity $F_{N+1, r} = \mathcal{P}_{r \leftrightarrow N+1}(F_N^\complement \times
\mathbb{R}^3) \cap E'_{N+1, r}$ for $N \ge 1$. -/
theorem setFAt_eq_swap_preimage_inter_shellEAt {N : ℕ} (hN : 1 ≤ N) (r : Fin (N + 1)) :
    setFAt N r =
      permCoord (Equiv.swap r (Fin.last N)) ⁻¹' extendPhotonSet (setF N)ᶜ ∩ shellEAt N r := by
  ext k
  obtain ⟨e, he⟩ := exists_perm_removeCoord_permCoord_shell (Equiv.swap r (Fin.last N)) (Fin.last N)
  have hinit : Fin.init (permCoord (Equiv.swap r (Fin.last N)) k) =
      permCoord e (removeCoord r k) := by
    rw [← removeCoord_last, he k, Equiv.swap_apply_right]
  rw [mem_setFAt_iff_removeCoord_compl hN, mem_inter_iff, mem_preimage, mem_extendPhotonSet,
    hinit, mem_compl_iff, mem_compl_iff, mem_setF_permCoord]

/-- Diagonal indicator reduction: if `h` vanishes whenever its photon configuration lies in $F_N$,
then $1_{F_{N+1, r} \times \mathbb{R}^3} \hat A^+_{N, r} h = 1_{E'_{N+1, r} \times \mathbb{R}^3}
\hat A^+_{N, r} h$ for $N \ge 1$. -/
theorem indicator_setFAt_aPlusTerm_eq_shellEAt {N : ℕ} (hN : 1 ≤ N) (r : Fin (N + 1))
    {h : ConfigSpace N → ℂ} (hh : ∀ y : ConfigSpace N, y.1 ∈ setF N → h y = 0) :
    (setFAt N r ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm N r h) =
      (shellEAt N r ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm N r h) := by
  ext x
  by_cases hxE : x.1 ∈ shellEAt N r
  · by_cases hrem : removeCoord r x.1 ∈ setF N
    · have hxnotF : x ∉ setFAt N r ×ˢ (Set.univ : Set Vec3) := fun hm ↦
        ((mem_setFAt_iff_removeCoord_compl hN r x.1).mp hm.1).1 hrem
      have hxmemE : x ∈ shellEAt N r ×ˢ (Set.univ : Set Vec3) := ⟨hxE, trivial⟩
      rw [Set.indicator_of_notMem hxnotF, Set.indicator_of_mem hxmemE, aPlusTerm_apply,
        hh (removeCoord r x.1, x.2 + x.1 r) hrem, mul_zero]
    · have hxmemF : x ∈ setFAt N r ×ˢ (Set.univ : Set Vec3) :=
        ⟨(mem_setFAt_iff_removeCoord_compl hN r x.1).mpr ⟨hrem, hxE⟩, trivial⟩
      have hxmemE : x ∈ shellEAt N r ×ˢ (Set.univ : Set Vec3) := ⟨hxE, trivial⟩
      rw [Set.indicator_of_mem hxmemF, Set.indicator_of_mem hxmemE]
  · have hxnotF : x ∉ setFAt N r ×ˢ (Set.univ : Set Vec3) := fun hm ↦ hxE hm.1.2
    have hxnotE : x ∉ shellEAt N r ×ˢ (Set.univ : Set Vec3) := fun hm ↦ hxE hm.1
    rw [Set.indicator_of_notMem hxnotF, Set.indicator_of_notMem hxnotE]

end Papers.arxiv_2311_12870
end
end
