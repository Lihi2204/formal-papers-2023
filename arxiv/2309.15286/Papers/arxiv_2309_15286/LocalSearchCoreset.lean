module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gollapudi, Sepideh Mahabadi,
   Varun Sivashankar, "Composable Coresets for Determinant Maximization: Greedy is Almost
   Optimal", arXiv:2309.15286, https://arxiv.org/abs/2309.15286. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_15286.Defs
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Valid Theorems: Local-Search Composable Coresets, Matrix Determinant Lemma, and Tightness

Formalizes all mathematically valid results in Gollapudi, Mahabadi, and Sivashankar,
*Composable Coresets for Determinant Maximization: Greedy is Almost Optimal* (`arXiv:2309.15286`),
under standard Lean axioms:

## Main results

- `matrix_determinant_lemma`: Lemma 6 (, `main.tex:296-301`), recalling
  `PaperLib.LinearAlgebra.Matrix.Woodbury`'s `Matrix.det_add_vecMulVec`.
- `exists_mem_infDist_ge_of_isLocallyOptimal`: `k`-directional height bound `2 * k * (1 + ε)`
  for any `(1 + ε)`-locally optimal `k`-subset of positive volume, for all `ε ≥ 0`
  (Remark 3, `main.tex:178-180`).
- `locally_optimal_composable_coreset` and `local_search_composable_coreset`:
  Theorem 2 (, `main.tex:170-176`) for all `ε ≥ 0`.
- `greedy_local_optimality_lower_bound`: Theorem 9 (Tightness of Local Optimality,
  `main.tex:487-495`), showing ratio `√k` for every `k ≥ 1`.
- `prod_one_add_sqrt_lt_two_pow_mul_sqrt_factorial`: Remark 11 (`main.tex:525-528`).
- `local_search_composable_coreset_witness`: non-degenerate intended-domain joint-hypothesis
  witness for Theorem 2.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2309_15286

/-! ### Lemma 6: Matrix Determinant Lemma -/

/-- Lemma 6 (, Matrix Determinant Lemma, `main.tex:296-301`):
for an invertible square matrix `M` over a commutative ring `R`,
`(M + u vᵀ).det = (1 + vᵀ M⁻¹ u) * M.det`. -/
theorem matrix_determinant_lemma {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {M : Matrix n n R} (hM : IsUnit M) (u v : n → R) :
    (M + Matrix.vecMulVec u v).det = (1 + v ⬝ᵥ (M⁻¹ *ᵥ u)) * M.det := by
  rw [mul_comm]
  exact Matrix.det_add_vecMulVec hM u v

/-! ### Theorem 2 & Remark 3: Local Search Composable Coresets for All `ε ≥ 0` -/

section LocalSearchCoreset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any `IsLocalSearchOutput` with `0 ≤ ε` and `0 < maxDet k P` has positive volume. -/
theorem IsLocalSearchOutput.finsetVol_pos {P C : Finset E} {k : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hLS : IsLocalSearchOutput P C k ε) (hdet : 0 < maxDet k P) :
    0 < finsetVol C := by
  obtain ⟨C₀, hC₀, hreach, -⟩ := isLocalSearchOutput_iff.mp hLS
  have hmaxVol_pos : 0 < maxVol k P := by
    by_contra hle
    push Not at hle
    have hzero : maxVol k P = 0 := le_antisymm hle (maxVol_nonneg k P)
    rw [maxDet_eq_sq, hzero, zero_pow two_ne_zero] at hdet
    exact lt_irrefl 0 hdet
  have hC₀_pos : 0 < finsetVol C₀ := finsetVol_pos_of_isGreedyOutput hC₀ hmaxVol_pos
  have hmono : ∀ S T : Finset E, Relation.ReflTransGen (LocalSearchStep P ε) S T →
      S ⊆ P → S.card = k → finsetVol S ≤ finsetVol T := by
    intro S T h
    induction h with
    | refl => intro _ _; exact le_rfl
    | @tail b c _ hstep ih =>
      intro hSP hScard
      have hreach_sub : ∀ X Y, Relation.ReflTransGen (LocalSearchStep P ε) X Y →
          X ⊆ P → X.card = k → Y ⊆ P ∧ Y.card = k := by
        intro X Y hXY
        induction hXY with
        | refl => intro h1 h2; exact ⟨h1, h2⟩
        | @tail y z _ hst ihy =>
          intro h1 h2
          obtain ⟨hy1, hy2⟩ := ihy h1 h2
          obtain ⟨hz1, hz2, -⟩ := hst.subset_card_lt hε hy1 hy2
          exact ⟨hz1, hz2⟩
      obtain ⟨hb1, hb2⟩ := hreach_sub S b ‹_› hSP hScard
      obtain ⟨-, -, hlt⟩ := hstep.subset_card_lt hε hb1 hb2
      exact le_trans (ih hSP hScard) hlt.le
  obtain ⟨hsub₀, hcard₀⟩ := hC₀.subset_and_card
  exact lt_of_lt_of_le hC₀_pos (hmono C₀ C hreach hsub₀ hcard₀)

/-- Core `k`-directional height lemma behind Theorem 2 and Remark 3
(`main.tex:170-180`): if `C ⊆ P` is a `(1 + ε)`-locally optimal `k`-subset with `0 < finsetVol C`
and `0 ≤ ε`, then for every finite-dimensional subspace `H` with `Module.finrank ℝ H < k` and
every `p ∈ P`, there exists `c ∈ C` with
`Metric.infDist p H ≤ 2 * k * (1 + ε) * Metric.infDist c H`. -/
theorem exists_mem_infDist_ge_of_isLocallyOptimal {P C : Finset E} {k : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hloc : IsLocallyOptimal P C k ε) (hpos : 0 < finsetVol C)
    (H : Submodule ℝ E) [FiniteDimensional ℝ H] (hHdim : Module.finrank ℝ H < k)
    {p : E} (hp : p ∈ P) :
    ∃ c ∈ C, Metric.infDist p (H : Set E) ≤
      2 * (k : ℝ) * (1 + ε) * Metric.infDist c (H : Set E) := by
  classical
  have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hHdim
  have hCne : C.Nonempty := Finset.card_pos.mp (hloc.card_eq.symm ▸ hk_pos)
  obtain ⟨cmax, hcmax_mem, hcmax_ge⟩ :=
    Finset.exists_max_image C (fun c ↦ Metric.infDist c (H : Set E)) hCne
  refine ⟨cmax, hcmax_mem, ?_⟩
  let D : ℝ := Metric.infDist cmax (H : Set E)
  have hD_nonneg : 0 ≤ D := Metric.infDist_nonneg
  have hc_le_D : ∀ c ∈ C, Metric.infDist c (H : Set E) ≤ D := hcmax_ge
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  have h1ε_pos : 0 < 1 + ε := by linarith
  by_cases hpC : p ∈ C
  · have hfactor : (1 : ℝ) ≤ 2 * (k : ℝ) * (1 + ε) := by nlinarith
    calc Metric.infDist p (H : Set E) ≤ D := hc_le_D p hpC
      _ = 1 * D := (one_mul D).symm
      _ ≤ (2 * (k : ℝ) * (1 + ε)) * D := mul_le_mul_of_nonneg_right hfactor hD_nonneg
  -- Now p ∈ P \ C. Enumerate C as a basis `c : Fin k → E` of `L = span(C)`.
  let e : Fin k ≃ C := (C.equivFin.trans (finCongr hloc.card_eq)).symm
  let c : Fin k → E := fun j ↦ (e j : E)
  have hc_mem : ∀ j : Fin k, c j ∈ C := fun j ↦ (e j).2
  have hc_inj : Function.Injective c := fun i j hij ↦ e.injective (Subtype.ext hij)
  have hc_li : LinearIndependent ℝ c := by
    have hliC := (finsetVol_pos_iff_linearIndependent C).mp hpos
    exact hliC.comp e e.injective
  let L : Submodule ℝ E := Submodule.span ℝ (C : Set E)
  have hL_range : L = Submodule.span ℝ (Set.range c) := by
    apply congrArg (Submodule.span ℝ)
    ext x
    simp only [Finset.mem_coe, Set.mem_range, c]
    constructor
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
    · rintro ⟨j, rfl⟩; exact (e j).2
  have : FiniteDimensional ℝ L := FiniteDimensional.span_of_finite ℝ C.finite_toSet
  have : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  have hL_rank : Module.finrank ℝ L = k := by
    rw [hL_range, finrank_span_eq_card hc_li, Fintype.card_fin]
  -- Decompose `p = p_par + p_perp` with `p_par ∈ L` and `p_perp ∈ Lᗮ`.
  let p_par : E := L.starProjection p
  let p_perp : E := p - p_par
  have hp_par_mem : p_par ∈ L := L.starProjection_apply_mem p
  have hp_perp_orth : p_perp ∈ Lᗮ := L.sub_starProjection_mem_orthogonal p
  have hp_eq : p = p_par + p_perp := by simp [p_perp]
  -- Express `p_par = ∑ j, lam j • c j`.
  have hp_par_range : p_par ∈ Submodule.span ℝ (Set.range c) := hL_range ▸ hp_par_mem
  obtain ⟨lam, hlam⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp_par_range
  -- For each `j`, define the hyperplane `W j = span(C \ {c j})` and height residual `hvec j`.
  let W : Fin k → Submodule ℝ E := fun j ↦ Submodule.span ℝ ((C.erase (c j) : Finset E) : Set E)
  have : ∀ j, FiniteDimensional ℝ (W j) := fun j ↦
    FiniteDimensional.span_of_finite ℝ (C.erase (c j)).finite_toSet
  have : ∀ j, CompleteSpace (W j) := fun j ↦ FiniteDimensional.completeSpace ℝ (W j)
  let hvec : Fin k → E := fun j ↦ c j - (W j).starProjection (c j)
  have hW_le_L : ∀ j, W j ≤ L := fun j ↦
    Submodule.span_mono (Finset.coe_subset.mpr (Finset.erase_subset (c j) C))
  have hhvec_mem_L : ∀ j, hvec j ∈ L := fun j ↦
    L.sub_mem (Submodule.subset_span (hc_mem j)) (hW_le_L j ((W j).starProjection_apply_mem (c j)))
  have hhvec_orth_W : ∀ j, hvec j ∈ (W j)ᗮ := fun j ↦
    (W j).sub_starProjection_mem_orthogonal (c j)
  have hvol_factor : ∀ j, finsetVol C = ‖hvec j‖ * finsetVol (C.erase (c j)) := by
    intro j
    have hins : insert (c j) (C.erase (c j)) = C := Finset.insert_erase (hc_mem j)
    have hnot : c j ∉ C.erase (c j) := Finset.notMem_erase (c j) C
    conv_lhs => rw [← hins]
    rw [finsetVol_insert _ hnot, infDist_submodule_eq_norm_sub_starProjection (W j) (c j)]
  have hhvec_norm_pos : ∀ j, 0 < ‖hvec j‖ := by
    intro j
    have hEq := hvol_factor j
    by_contra hle
    push Not at hle
    have hzero : ‖hvec j‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [hzero, zero_mul] at hEq
    exact hpos.ne' hEq
  have herase_vol_pos : ∀ j, 0 < finsetVol (C.erase (c j)) := by
    intro j
    have hEq := hvol_factor j
    by_contra hle
    push Not at hle
    have hzero : finsetVol (C.erase (c j)) = 0 := le_antisymm hle (finsetVol_nonneg _)
    rw [hzero, mul_zero] at hEq
    exact hpos.ne' hEq
  -- Step 1: For every `j`, `|lam j| ≤ 1 + ε` and `‖p_perp‖ ≤ (1 + ε) * ‖hvec j‖`.
  have hswap_bounds : ∀ j : Fin k, |lam j| ≤ 1 + ε ∧ ‖p_perp‖ ≤ (1 + ε) * ‖hvec j‖ := by
    intro j
    have hp_not_erase : p ∉ C.erase (c j) := fun h ↦ hpC (Finset.mem_of_mem_erase h)
    have hloc_j : finsetVol (swapFinset C (c j) p) ≤ (1 + ε) * finsetVol C :=
      hloc.swap_le (hc_mem j) hp hpC
    rw [swapFinset_eq_insert_erase, finsetVol_insert _ hp_not_erase,
      infDist_submodule_eq_norm_sub_starProjection (W j) p, hvol_factor j] at hloc_j
    have hproj_le : ‖p - (W j).starProjection p‖ ≤ (1 + ε) * ‖hvec j‖ := by
      have hmul : ‖p - (W j).starProjection p‖ * finsetVol (C.erase (c j)) ≤
          ((1 + ε) * ‖hvec j‖) * finsetVol (C.erase (c j)) := by
        simpa [mul_assoc] using hloc_j
      exact le_of_mul_le_mul_right hmul (herase_vol_pos j)
    -- Compute `p - (W j).starProjection p = p_perp + lam j • hvec j`.
    have hp_perp_proj : (W j).starProjection p_perp = 0 := by
      have horth_Wj : p_perp ∈ (W j)ᗮ := Submodule.orthogonal_le (hW_le_L j) hp_perp_orth
      exact (W j).starProjection_apply_eq_zero_iff.mpr horth_Wj
    have hcr_res : ∀ r : Fin k,
        c r - (W j).starProjection (c r) = if r = j then hvec j else 0 := by
      intro r
      split_ifs with hr
      · subst hr; rfl
      · have hmem : c r ∈ W j :=
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_erase.mpr
            ⟨fun heq ↦ hr (hc_inj heq), hc_mem r⟩))
        have hfix : (W j).starProjection (c r) = c r :=
          Submodule.starProjection_eq_self_iff.mpr hmem
        simp [hfix]
    have hres_eq : p - (W j).starProjection p = p_perp + lam j • hvec j := by
      rw [hp_eq, map_add, hp_perp_proj, add_zero, add_sub_right_comm, ← hlam, map_sum,
        ← Finset.sum_sub_distrib]
      have hsum : ∑ r : Fin k, (lam r • c r - (W j).starProjection (lam r • c r)) =
          lam j • hvec j := by
        calc ∑ r : Fin k, (lam r • c r - (W j).starProjection (lam r • c r))
            = ∑ r : Fin k, lam r • (c r - (W j).starProjection (c r)) := by
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [map_smul, smul_sub]
          _ = ∑ r : Fin k, if r = j then lam j • hvec j else 0 := by
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [hcr_res r]
                split_ifs with hr
                · subst hr; rfl
                · simp
          _ = lam j • hvec j := by simp
      rw [hsum, add_comm]
    -- Orthogonality: `⟪p_perp, lam j • hvec j⟫ = 0`.
    have horth_inner : ⟪p_perp, lam j • hvec j⟫ = 0 := by
      rw [inner_smul_right, Submodule.inner_left_of_mem_orthogonal (hhvec_mem_L j) hp_perp_orth,
        mul_zero]
    have hpyth : ‖p - (W j).starProjection p‖ ^ 2 =
        ‖p_perp‖ ^ 2 + (|lam j| * ‖hvec j‖) ^ 2 := by
      rw [hres_eq, norm_add_sq_real, horth_inner, mul_zero, add_zero, norm_smul, Real.norm_eq_abs]
    have hsq_bound : ‖p_perp‖ ^ 2 + (|lam j| * ‖hvec j‖) ^ 2 ≤ ((1 + ε) * ‖hvec j‖) ^ 2 := by
      rw [← hpyth]
      exact pow_le_pow_left₀ (norm_nonneg _) hproj_le 2
    have hlam_mul : |lam j| * ‖hvec j‖ ≤ (1 + ε) * ‖hvec j‖ := by
      have hsq : (|lam j| * ‖hvec j‖) ^ 2 ≤ ((1 + ε) * ‖hvec j‖) ^ 2 := by
        nlinarith [sq_nonneg ‖p_perp‖]
      exact le_of_sq_le_sq hsq (mul_nonneg h1ε_pos.le (norm_nonneg _))
    have hperp_le : ‖p_perp‖ ≤ (1 + ε) * ‖hvec j‖ := by
      have hsq : ‖p_perp‖ ^ 2 ≤ ((1 + ε) * ‖hvec j‖) ^ 2 := by
        nlinarith [sq_nonneg (|lam j| * ‖hvec j‖)]
      exact le_of_sq_le_sq hsq (mul_nonneg h1ε_pos.le (norm_nonneg _))
    exact ⟨le_of_mul_le_mul_right hlam_mul (hhvec_norm_pos j), hperp_le⟩
  -- Step 2: Bound `infDist p_par H ≤ k * (1 + ε) * D`.
  let projH : E →ₗ[ℝ] E := LinearMap.id - H.starProjection.toLinearMap
  have hprojH_norm : ∀ x : E, ‖projH x‖ = Metric.infDist x (H : Set E) := by
    intro x
    rw [infDist_submodule_eq_norm_sub_starProjection H x]
    rfl
  have hpar_bound : Metric.infDist p_par (H : Set E) ≤ (k : ℝ) * (1 + ε) * D := by
    rw [← hprojH_norm, ← hlam, map_sum]
    calc ‖∑ j : Fin k, projH (lam j • c j)‖
        ≤ ∑ j : Fin k, ‖projH (lam j • c j)‖ := norm_sum_le _ _
      _ = ∑ j : Fin k, |lam j| * Metric.infDist (c j) (H : Set E) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, norm_smul, Real.norm_eq_abs, hprojH_norm]
      _ ≤ ∑ _j : Fin k, (1 + ε) * D := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul (hswap_bounds j).1 (hc_le_D (c j) (hc_mem j))
              Metric.infDist_nonneg h1ε_pos.le
      _ = (k : ℝ) * ((1 + ε) * D) := by simp
      _ = (k : ℝ) * (1 + ε) * D := by ring
  -- Step 3: Find a unit vector `u ∈ L ∩ Hᗮ` and deduce `∃ j, ‖hvec j‖ ≤ k * D`.
  let φ : L →ₗ[ℝ] H := H.orthogonalProjectionOnto.toLinearMap.comp L.subtype
  have hker_nontriv : ∃ u₀ : L, u₀ ≠ 0 ∧ φ u₀ = 0 := by
    by_contra hall
    push Not at hall
    have hinj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      by_contra hne
      exact hall x hne (LinearMap.mem_ker.mp hx)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [hL_rank] at hle
    omega
  obtain ⟨u₀, hu₀_ne, hu₀_ker⟩ := hker_nontriv
  have hu₀_norm_pos : 0 < ‖(u₀ : E)‖ := norm_pos_iff.mpr (by simpa using hu₀_ne)
  let u : E := ‖(u₀ : E)‖⁻¹ • (u₀ : E)
  have hu_mem_L : u ∈ L := L.smul_mem _ u₀.2
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu₀_norm_pos),
      inv_mul_cancel₀ hu₀_norm_pos.ne']
  have hu_orth_H : u ∈ Hᗮ := by
    have hu₀_orth : (u₀ : E) ∈ Hᗮ := by
      rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff]
      exact hu₀_ker
    exact Hᗮ.smul_mem _ hu₀_orth
  have hu_inner_le : ∀ j : Fin k, |⟪u, c j⟫| ≤ D := by
    intro j
    have horth_p : ⟪u, H.starProjection (c j)⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (H.starProjection_apply_mem (c j)) hu_orth_H
    have hEq : ⟪u, c j⟫ = ⟪u, c j - H.starProjection (c j)⟫ := by
      rw [inner_sub_right, horth_p, sub_zero]
    rw [hEq]
    calc |⟪u, c j - H.starProjection (c j)⟫|
        ≤ ‖u‖ * ‖c j - H.starProjection (c j)‖ := abs_real_inner_le_norm _ _
      _ = Metric.infDist (c j) (H : Set E) := by
            rw [hu_norm, one_mul, infDist_submodule_eq_norm_sub_starProjection H (c j)]
      _ ≤ D := hc_le_D (c j) (hc_mem j)
  -- Express `u` in the dual biorthogonal basis `{hvec j / ‖hvec j‖²}` of `L`.
  let w : E := ∑ j : Fin k, (⟪u, c j⟫ / ‖hvec j‖ ^ 2) • hvec j
  have hw_mem_L : w ∈ L := L.sum_mem fun j _ ↦ L.smul_mem _ (hhvec_mem_L j)
  have hinner_hvec_c : ∀ j r : Fin k, ⟪hvec j, c r⟫ = if r = j then ‖hvec j‖ ^ 2 else 0 := by
    intro j r
    rcases eq_or_ne r j with rfl | hr
    · simp only [↓reduceIte]
      have hdecomp : c r = hvec r + (W r).starProjection (c r) := by simp [hvec]
      conv_lhs => rw [hdecomp]
      rw [inner_add_right,
        Submodule.inner_left_of_mem_orthogonal ((W r).starProjection_apply_mem (c r))
          (hhvec_orth_W r), add_zero, real_inner_self_eq_norm_sq]
    · simp only [hr, ↓reduceIte]
      have hmem : c r ∈ W j :=
        Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨fun heq ↦ hr (hc_inj heq), hc_mem r⟩))
      exact Submodule.inner_left_of_mem_orthogonal hmem (hhvec_orth_W j)
  have hu_eq_w : u = w := by
    have hdiff_mem : u - w ∈ L := L.sub_mem hu_mem_L hw_mem_L
    have hdiff_orth : u - w ∈ Lᗮ := by
      rw [hL_range, Submodule.mem_orthogonal']
      intro z hz
      refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun a _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hz
      obtain ⟨r, rfl⟩ := hy
      rw [inner_sub_left]
      have hw_r : ⟪w, c r⟫ = ⟪u, c r⟫ := by
        simp only [w, sum_inner, real_inner_smul_left]
        calc ∑ j : Fin k, ⟪u, c j⟫ / ‖hvec j‖ ^ 2 * ⟪hvec j, c r⟫
            = ∑ j : Fin k, if r = j then ⟪u, c r⟫ else 0 := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [hinner_hvec_c j r]
                split_ifs with hrj
                · subst hrj
                  have hne : ‖hvec r‖ ^ 2 ≠ 0 := pow_ne_zero 2 (hhvec_norm_pos r).ne'
                  exact div_mul_cancel₀ _ hne
                · ring
          _ = ⟪u, c r⟫ := by simp
      linarith
    have hnorm0 : ⟪u - w, u - w⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hdiff_mem hdiff_orth
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm0)
  -- Pick `jmin` minimizing `‖hvec j‖` and deduce `‖hvec jmin‖ ≤ k * D`.
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
  obtain ⟨jmin, -, hjmin_le⟩ :=
    Finset.exists_min_image Finset.univ (fun j : Fin k ↦ ‖hvec j‖) huniv_ne
  have hmin_pos : 0 < ‖hvec jmin‖ := hhvec_norm_pos jmin
  have h1_le_sum : (1 : ℝ) ≤ (k : ℝ) * (D / ‖hvec jmin‖) := by
    calc (1 : ℝ) = ‖u‖ := hu_norm.symm
      _ = ‖w‖ := by rw [hu_eq_w]
      _ ≤ ∑ j : Fin k, ‖(⟪u, c j⟫ / ‖hvec j‖ ^ 2) • hvec j‖ := norm_sum_le _ _
      _ = ∑ j : Fin k, |⟪u, c j⟫| / ‖hvec j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (hhvec_norm_pos j))]
            have hne : ‖hvec j‖ ≠ 0 := (hhvec_norm_pos j).ne'
            field_simp [hne]
      _ ≤ ∑ _j : Fin k, D / ‖hvec jmin‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            calc |⟪u, c j⟫| / ‖hvec j‖ ≤ D / ‖hvec j‖ :=
                  div_le_div_of_nonneg_right (hu_inner_le j) (hhvec_norm_pos j).le
              _ ≤ D / ‖hvec jmin‖ :=
                  div_le_div_of_nonneg_left hD_nonneg hmin_pos (hjmin_le j (Finset.mem_univ j))
      _ = (k : ℝ) * (D / ‖hvec jmin‖) := by simp
  have hhmin_le : ‖hvec jmin‖ ≤ (k : ℝ) * D := by
    have hmul := mul_le_mul_of_nonneg_right h1_le_sum hmin_pos.le
    rw [one_mul, mul_assoc, div_mul_cancel₀ D hmin_pos.ne'] at hmul
    exact hmul
  have hperp_bound : ‖p_perp‖ ≤ (k : ℝ) * (1 + ε) * D := by
    calc ‖p_perp‖ ≤ (1 + ε) * ‖hvec jmin‖ := (hswap_bounds jmin).2
      _ ≤ (1 + ε) * ((k : ℝ) * D) := mul_le_mul_of_nonneg_left hhmin_le h1ε_pos.le
      _ = (k : ℝ) * (1 + ε) * D := by ring
  -- Step 4: Combine parallel and perpendicular bounds via triangle inequality.
  have hinf_perp : Metric.infDist p_perp (H : Set E) ≤ ‖p_perp‖ := by
    calc Metric.infDist p_perp (H : Set E) ≤ dist p_perp 0 :=
          Metric.infDist_le_dist_of_mem (H.zero_mem)
      _ = ‖p_perp‖ := dist_zero_right p_perp
  calc Metric.infDist p (H : Set E)
      = ‖projH (p_par + p_perp)‖ := by rw [hp_eq, hprojH_norm]
    _ = ‖projH p_par + projH p_perp‖ := by rw [map_add]
    _ ≤ ‖projH p_par‖ + ‖projH p_perp‖ := norm_add_le _ _
    _ = Metric.infDist p_par (H : Set E) + Metric.infDist p_perp (H : Set E) := by
          rw [hprojH_norm, hprojH_norm]
    _ ≤ (k : ℝ) * (1 + ε) * D + ‖p_perp‖ := add_le_add hpar_bound hinf_perp
    _ ≤ (k : ℝ) * (1 + ε) * D + (k : ℝ) * (1 + ε) * D := by linarith
    _ = 2 * (k : ℝ) * (1 + ε) * D := by ring

/-- Volume form of Theorem 2 (, `main.tex:170-176`) and Remark 3
(`main.tex:178-180`), valid for every `ε ≥ 0` and every collection of `(1 + ε)`-locally optimal
coresets `C i ⊆ P i` of size `k` with positive volume. -/
theorem locally_optimal_composable_coreset_vol {m k : ℕ} {ε : ℝ}
    (P C : Fin m → Finset E) (hε : 0 ≤ ε)
    (hloc : ∀ i : Fin m, IsLocallyOptimal (P i) (C i) k ε)
    (hpos : ∀ i : Fin m, 0 < finsetVol (C i)) :
    maxVol k (finsetBiUnion P) ≤
      (2 * (k : ℝ) * (1 + ε)) ^ k * maxVol k (finsetBiUnion C) := by
  classical
  have hfactor_nonneg : 0 ≤ 2 * (k : ℝ) * (1 + ε) := by positivity
  rw [maxVol_le_iff (mul_nonneg (pow_nonneg hfactor_nonneg k) (maxVol_nonneg k _))]
  intro S hSP hScard
  let eS : Fin k ≃ S := (S.equivFin.trans (finCongr hScard)).symm
  let o : Fin k → E := fun r ↦ (eS r : E)
  have ho_mem : ∀ r : Fin k, o r ∈ finsetBiUnion P := fun r ↦ hSP (eS r).2
  have hSvol : finsetVol S = InnerProductSpace.parallelepipedVol o :=
    finsetVol_eq_parallelepipedVol eS
  rw [hSvol]
  by_cases hvol0 : InnerProductSpace.parallelepipedVol o = 0
  · rw [hvol0]
    exact mul_nonneg (pow_nonneg hfactor_nonneg k) (maxVol_nonneg k _)
  have ho_pos : 0 < InnerProductSpace.parallelepipedVol o :=
    lt_of_le_of_ne (InnerProductSpace.parallelepipedVol_nonneg o) (Ne.symm hvol0)
  -- Inductive replacement of `o 0, ..., o (t-1)` with elements of `finsetBiUnion C`.
  have hexchange : ∀ t : ℕ, t ≤ k →
      ∃ a : Fin k → E,
        (∀ r : Fin k, r.val < t → a r ∈ finsetBiUnion C) ∧
        (∀ r : Fin k, t ≤ r.val → a r = o r) ∧
        InnerProductSpace.parallelepipedVol o ≤
          (2 * (k : ℝ) * (1 + ε)) ^ t * InnerProductSpace.parallelepipedVol a := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨o, fun r hr ↦ absurd hr (Nat.not_lt_zero _), fun _ _ ↦ rfl, by simp⟩
    | succ t ih =>
      intro hts
      obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      subst hk'
      obtain ⟨a, ha_lt, ha_ge, hvol_le⟩ := ih (Nat.le_of_succ_le hts)
      let idx : Fin (k' + 1) := ⟨t, hts⟩
      have ha_idx : a idx = o idx := ha_ge idx le_rfl
      obtain ⟨i, hi⟩ := mem_finsetBiUnion_iff.mp (ha_idx ▸ ho_mem idx)
      let H : Submodule ℝ E :=
        Submodule.span ℝ (Set.range (a ∘ idx.succAbove))
      have : FiniteDimensional ℝ H := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
      have hHdim : Module.finrank ℝ H < k' + 1 := by
        let Simg : Finset E := Finset.univ.image (a ∘ idx.succAbove)
        have hH_eq : H = Submodule.span ℝ (Simg : Set E) := by
          apply congrArg (Submodule.span ℝ)
          ext x
          simp [Simg]
        have hle1 : Module.finrank ℝ H ≤ Simg.card := by
          rw [hH_eq]
          simpa using (finrank_span_le_card (R := ℝ) (Simg : Set E))
        have hle2 : Simg.card ≤ k' := by
          simpa [Simg] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin k')))
            (f := a ∘ idx.succAbove))
        omega
      obtain ⟨cstar, hcstar_mem, hdist_le⟩ :=
        exists_mem_infDist_ge_of_isLocallyOptimal hε (hloc i) (hpos i) H hHdim hi
      let a' : Fin (k' + 1) → E := Function.update a idx cstar
      have ha'_comp : a' ∘ idx.succAbove = a ∘ idx.succAbove := by
        funext j
        simp [a']
      have hstep_vol : InnerProductSpace.parallelepipedVol a ≤
          (2 * ((k' + 1 : ℕ) : ℝ) * (1 + ε)) * InnerProductSpace.parallelepipedVol a' := by
        rw [InnerProductSpace.parallelepipedVol_eq_infDist_mul a idx,
          InnerProductSpace.parallelepipedVol_eq_infDist_mul a' idx, ha'_comp]
        have ha'idx : a' idx = cstar := Function.update_self idx cstar a
        rw [ha'idx]
        calc Metric.infDist (a idx) (H : Set E) *
              InnerProductSpace.parallelepipedVol (a ∘ idx.succAbove)
            ≤ (2 * ((k' + 1 : ℕ) : ℝ) * (1 + ε) * Metric.infDist cstar (H : Set E)) *
              InnerProductSpace.parallelepipedVol (a ∘ idx.succAbove) :=
              mul_le_mul_of_nonneg_right hdist_le (InnerProductSpace.parallelepipedVol_nonneg _)
          _ = (2 * ((k' + 1 : ℕ) : ℝ) * (1 + ε)) *
              (Metric.infDist cstar (H : Set E) *
                InnerProductSpace.parallelepipedVol (a ∘ idx.succAbove)) := by ring
      refine ⟨a', ?_, ?_, ?_⟩
      · intro r hr
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
        · have hne : r ≠ idx := fun h ↦ (ne_of_lt hlt) (congrArg Fin.val h)
          rw [show a' r = a r from Function.update_of_ne hne cstar a]
          exact ha_lt r hlt
        · have hEq : r = idx := Fin.ext heq
          rw [hEq, show a' idx = cstar from Function.update_self idx cstar a]
          exact mem_finsetBiUnion_iff.mpr ⟨i, hcstar_mem⟩
      · intro r hr
        have hne : r ≠ idx := fun h ↦ by
          have : r.val = t := congrArg Fin.val h
          omega
        rw [show a' r = a r from Function.update_of_ne hne cstar a]
        exact ha_ge r (Nat.le_of_succ_le hr)
      · calc InnerProductSpace.parallelepipedVol o
            ≤ (2 * ((k' + 1 : ℕ) : ℝ) * (1 + ε)) ^ t * InnerProductSpace.parallelepipedVol a :=
              hvol_le
          _ ≤ (2 * ((k' + 1 : ℕ) : ℝ) * (1 + ε)) ^ t *
              ((2 * ((k' + 1 : ℕ) : ℝ) * (1 + ε)) * InnerProductSpace.parallelepipedVol a') :=
              mul_le_mul_of_nonneg_left hstep_vol (pow_nonneg hfactor_nonneg t)
          _ = (2 * ((k' + 1 : ℕ) : ℝ) * (1 + ε)) ^ (t + 1) *
              InnerProductSpace.parallelepipedVol a' := by
              rw [pow_succ]; ring
  obtain ⟨a, ha_mem, -, hvol_bound⟩ := hexchange k le_rfl
  have ha_pos : 0 < InnerProductSpace.parallelepipedVol a := by
    by_contra hle
    push Not at hle
    have hzero : InnerProductSpace.parallelepipedVol a = 0 :=
      le_antisymm hle (InnerProductSpace.parallelepipedVol_nonneg a)
    rw [hzero, mul_zero] at hvol_bound
    exact not_lt_of_ge hvol_bound ho_pos
  have ha_inj : Function.Injective a :=
    ((InnerProductSpace.parallelepipedVol_pos_iff_linearIndependent a).mp ha_pos).injective
  have hsubC : rangeFinset a ⊆ finsetBiUnion C := by
    intro x hx
    obtain ⟨r, rfl⟩ := mem_rangeFinset_iff.mp hx
    exact ha_mem r r.isLt
  have hcardC : (rangeFinset a).card = k := card_rangeFinset_of_injective ha_inj
  have ha_le_max : InnerProductSpace.parallelepipedVol a ≤ maxVol k (finsetBiUnion C) := by
    rw [← finsetVol_rangeFinset_of_injective ha_inj]
    exact finsetVol_le_maxVol hsubC hcardC
  exact le_trans hvol_bound (mul_le_mul_of_nonneg_left ha_le_max (pow_nonneg hfactor_nonneg k))

/-- Theorem 2 (, `main.tex:170-176`) and Remark 3 (`main.tex:178-180`):
for any `ε ≥ 0` and any collection of `(1 + ε)`-locally optimal `k`-subsets `C i ⊆ P i` of
positive volume,
`maxDet k (⋃ i, P i) ≤ (2 * k * (1 + ε)) ^ (2 * k) * maxDet k (⋃ i, C i)`. -/
theorem locally_optimal_composable_coreset {m k : ℕ} {ε : ℝ}
    (P C : Fin m → Finset E) (hε : 0 ≤ ε)
    (hloc : ∀ i : Fin m, IsLocallyOptimal (P i) (C i) k ε)
    (hpos : ∀ i : Fin m, 0 < finsetVol (C i)) :
    maxDet k (finsetBiUnion P) ≤
      (2 * (k : ℝ) * (1 + ε)) ^ (2 * k) * maxDet k (finsetBiUnion C) := by
  have hvol := locally_optimal_composable_coreset_vol P C hε hloc hpos
  have hsq : maxVol k (finsetBiUnion P) ^ 2 ≤
      ((2 * (k : ℝ) * (1 + ε)) ^ k * maxVol k (finsetBiUnion C)) ^ 2 :=
    pow_le_pow_left₀ (maxVol_nonneg k _) hvol 2
  rw [maxDet_eq_sq, maxDet_eq_sq]
  calc maxVol k (finsetBiUnion P) ^ 2
      ≤ ((2 * (k : ℝ) * (1 + ε)) ^ k * maxVol k (finsetBiUnion C)) ^ 2 := hsq
    _ = ((2 * (k : ℝ) * (1 + ε)) ^ k) ^ 2 * maxVol k (finsetBiUnion C) ^ 2 := mul_pow _ _ 2
    _ = (2 * (k : ℝ) * (1 + ε)) ^ (2 * k) * maxVol k (finsetBiUnion C) ^ 2 := by
          rw [← pow_mul, mul_comm k 2]

/-- Theorem 2 (, `main.tex:170-176`) stated directly for outputs of
Algorithm 2 (`IsLocalSearchOutput`) on point sets `P i` of rank at least `k` (`0 < maxDet k (P i)`),
for any `ε ≥ 0` (Remark 3, `main.tex:178-180`). -/
theorem local_search_composable_coreset {m k : ℕ} {ε : ℝ}
    (P C : Fin m → Finset E) (hε : 0 ≤ ε)
    (hLS : ∀ i : Fin m, IsLocalSearchOutput (P i) (C i) k ε)
    (hdet : ∀ i : Fin m, 0 < maxDet k (P i)) :
    maxDet k (finsetBiUnion P) ≤
      (2 * (k : ℝ) * (1 + ε)) ^ (2 * k) * maxDet k (finsetBiUnion C) :=
  locally_optimal_composable_coreset P C hε
    (fun i ↦ (hLS i).isLocallyOptimal)
    (fun i ↦ (hLS i).finsetVol_pos hε (hdet i))

end LocalSearchCoreset

/-! ### Theorem 9: Tightness Lower Bound (`√k`) for Greedy Local Optimality -/

section TightnessLowerBound

private noncomputable def coordSwapEquiv {k : ℕ} (a b : Fin k) :
    EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap a b)

private lemma single_apply_eq {k : ℕ} (j t : Fin k) (a : ℝ) :
    (EuclideanSpace.single j a) t = if t = j then a else 0 := by
  simp [EuclideanSpace.single]

private lemma norm_single_eq {k : ℕ} (j : Fin k) (a : ℝ) :
    ‖EuclideanSpace.single j a‖ = |a| := by
  rw [EuclideanSpace.norm_eq]
  simp only [single_apply_eq]
  have hsum : ∑ t : Fin k, ‖if t = j then a else (0 : ℝ)‖ ^ 2 = |a| ^ 2 := by
    calc ∑ t : Fin k, ‖if t = j then a else (0 : ℝ)‖ ^ 2
        = ∑ t : Fin k, if t = j then |a| ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            split_ifs <;> simp
      _ = |a| ^ 2 := by simp
  rw [hsum, Real.sqrt_sq (abs_nonneg a)]

private lemma orthonormal_single_one (k : ℕ) :
    Orthonormal ℝ (fun j : Fin k ↦ EuclideanSpace.single j (1 : ℝ)) := by
  refine ⟨fun j ↦ by rw [norm_single_eq, abs_one], fun i j hij ↦ ?_⟩
  dsimp only
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, single_apply_eq]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  by_cases hti : t = i
  · subst hti; simp [hij]
  · simp [hti]

private lemma gram_det_eq_sq_det_of_rows {k : ℕ} (a : Fin k → EuclideanSpace ℝ (Fin k)) :
    (Matrix.gram ℝ a).det = (Matrix.of (fun i j : Fin k ↦ a i j)).det ^ 2 := by
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun i j ↦ a i j)
  have hgram : Matrix.gram ℝ a = M * Mᵀ := by
    ext i j
    simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  rw [hgram, Matrix.det_mul, Matrix.det_transpose, sq]

private lemma parallelepipedVol_eq_abs_det_of_rows {k : ℕ}
    (a : Fin k → EuclideanSpace ℝ (Fin k)) :
    InnerProductSpace.parallelepipedVol a =
      |(Matrix.of (fun i j : Fin k ↦ a i j)).det| := by
  rw [InnerProductSpace.parallelepipedVol_def, gram_det_eq_sq_det_of_rows, Real.sqrt_sq_eq_abs]

/-- Theorem 9 (Tightness of Local Optimality, `main.tex:487-495`):
for every `k ≥ 1`, there exist a finite set `P ⊆ ℝ^k` of `k + 1` points, a valid greedy sequence
`v : Fin k → ℝ^k` with `V = rangeFinset v` and `0 < finsetVol V`, and an unpicked point
`v_next ∈ P` (`v_next ∉ V`) such that swapping `v 0` for `v_next` multiplies the volume by
exact factor `√k`. -/
theorem greedy_local_optimality_lower_bound {k : ℕ} (hk : 1 ≤ k) :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin k))) (v : Fin k → EuclideanSpace ℝ (Fin k))
      (v_next : EuclideanSpace ℝ (Fin k)),
      P.card = k + 1 ∧
      IsGreedySeq P v ∧
      v_next ∈ P ∧
      v_next ∉ rangeFinset v ∧
      0 < finsetVol (rangeFinset v) ∧
      finsetVol (swapFinset (rangeFinset v) (v ⟨0, hk⟩) v_next) /
        finsetVol (rangeFinset v) = Real.sqrt k := by
  classical
  -- Handle `k = 1` separately because `(1) = √1 • e_0` in dimension 1.
  by_cases hk1 : k = 1
  · subst hk1
    let u0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let u1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1 : ℝ)
    have hne : u0 ≠ u1 := by
      intro h
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
      simp only [u0, u1, single_apply_eq, ↓reduceIte] at h0
      norm_num at h0
    let P : Finset (EuclideanSpace ℝ (Fin 1)) := {u0, u1}
    let v : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ u0
    have hrange : rangeFinset v = {u0} := by
      ext x
      simp only [mem_rangeFinset_iff, Finset.mem_singleton, v, exists_const]
      exact eq_comm
    have hswap : swapFinset (rangeFinset v) (v 0) u1 = {u1} := by
      rw [hrange, swapFinset_eq_insert_erase]
      simp [v]
    refine ⟨P, v, u1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.card_pair hne
    · rw [isGreedySeq_iff]
      refine ⟨fun _ ↦ by simp [P, v], fun i j _ ↦ Subsingleton.elim i j, fun i p hp _ ↦ ?_⟩
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      have hpref : prefixFinset v 0 = ∅ := by
        ext x; simp [mem_prefixFinset_iff]
      rw [hpref, finsetInsert_eq_insert, finsetInsert_eq_insert]
      change finsetVol {p} ≤ finsetVol {v 0}
      rw [finsetVol_singleton, finsetVol_singleton]
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact le_rfl
      · rw [Finset.mem_singleton.mp hp']
        simp [u0, u1, v]
    · simp [P]
    · rw [hrange]; simp [hne.symm]
    · rw [hrange, finsetVol_singleton, norm_single_eq]
      norm_num
    · rw [hswap, hrange, finsetVol_singleton, finsetVol_singleton, norm_single_eq, norm_single_eq]
      norm_num
  -- Case `k ≥ 2`: exact construction from `main.tex:494`.
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  let onesVec : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun _ : Fin k ↦ (1 : ℝ))
  let scaledE : Fin k → EuclideanSpace ℝ (Fin k) :=
    fun j ↦ Real.sqrt k • EuclideanSpace.single j (1 : ℝ)
  have hones_norm : ‖onesVec‖ = Real.sqrt k := by
    rw [EuclideanSpace.norm_eq]
    simp [onesVec]
  have hscaledE_norm : ∀ j : Fin k, ‖scaledE j‖ = Real.sqrt k := by
    intro j
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsqrt_pos, norm_single_eq, abs_one, mul_one]
  have hones_ne_scaledE : ∀ j : Fin k, onesVec ≠ scaledE j := by
    intro j hEq
    let r : Fin k := if j.val = 0 then ⟨1, hk2⟩ else ⟨0, hk⟩
    have hrj : r ≠ j := by
      intro hr
      by_cases hj0 : j.val = 0
      · have : (1 : ℕ) = 0 := by simpa [r, hj0] using congrArg Fin.val hr
        omega
      · have : (0 : ℕ) = j.val := by simpa [r, hj0] using congrArg Fin.val hr
        exact hj0 this.symm
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin k) ↦ x r) hEq
    simp only [onesVec, scaledE, PiLp.smul_apply, smul_eq_mul, single_apply_eq,
      hrj, ↓reduceIte, mul_zero] at hcoord
    norm_num at hcoord
  have hscaledE_inj : Function.Injective scaledE := by
    intro a b hab
    by_contra hne
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin k) ↦ x a) hab
    simp only [scaledE, PiLp.smul_apply, smul_eq_mul, single_apply_eq, ↓reduceIte, hne,
      mul_one, mul_zero] at hcoord
    exact hsqrt_pos.ne' hcoord
  -- Define `v : Fin k → ℝ^k` with `v 0 = onesVec`, `v (j+1) = scaledE j`,
  -- and `v_next = scaledE (k-1)`.
  let v : Fin k → EuclideanSpace ℝ (Fin k) := fun i ↦
    if h0 : i.val = 0 then onesVec else scaledE ⟨i.val - 1, by omega⟩
  let lastIdx : Fin k := ⟨k - 1, by omega⟩
  let v_next : EuclideanSpace ℝ (Fin k) := scaledE lastIdx
  let P : Finset (EuclideanSpace ℝ (Fin k)) := insert onesVec (Finset.univ.image scaledE)
  have hv_inj : Function.Injective v := by
    intro a b hab
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (by omega)
    · exfalso; simp only [v, ha0, hb0, ↓reduceDIte] at hab; exact hones_ne_scaledE _ hab
    · exfalso; simp only [v, ha0, hb0, ↓reduceDIte] at hab; exact hones_ne_scaledE _ hab.symm
    · simp only [v, ha0, hb0, ↓reduceDIte] at hab
      have hidx := hscaledE_inj hab
      exact Fin.ext (by have := congrArg Fin.val hidx; dsimp at this; omega)
  have hv_mem : ∀ i : Fin k, v i ∈ P := by
    intro i
    by_cases hi0 : i.val = 0
    · simp [v, hi0, P]
    · simp only [v, hi0, ↓reduceDIte, P, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact Or.inr ⟨⟨i.val - 1, by omega⟩, rfl⟩
  have hP_card : P.card = k + 1 := by
    have hnot : onesVec ∉ Finset.univ.image scaledE := by
      intro h
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
      exact hones_ne_scaledE j hj.symm
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hscaledE_inj,
      Finset.card_fin]
  have hvnext_mem : v_next ∈ P := by
    simp only [P, v_next, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr ⟨lastIdx, rfl⟩
  have hvnext_not : v_next ∉ rangeFinset v := by
    intro h
    obtain ⟨i, hi⟩ := mem_rangeFinset_iff.mp h
    by_cases hi0 : i.val = 0
    · simp only [v, hi0, ↓reduceDIte] at hi
      exact hones_ne_scaledE lastIdx hi
    · simp only [v, hi0, ↓reduceDIte] at hi
      have hidx := hscaledE_inj hi
      have hval : i.val - 1 = k - 1 := congrArg Fin.val hidx
      omega
  -- Verify `IsGreedySeq P v` via coordinate-swap symmetry.
  have hgreedy : IsGreedySeq P v := by
    rw [isGreedySeq_iff]
    refine ⟨hv_mem, hv_inj, fun i p hpP hpnot ↦ ?_⟩
    by_cases hi0 : i.val = 0
    · have hpref : prefixFinset v i = ∅ := by
        ext x
        simp only [mem_prefixFinset_iff, Finset.notMem_empty, iff_false, not_exists, not_and]
        intro j hj _
        have : j.val < i.val := hj
        omega
      rw [hpref, finsetInsert_eq_insert, finsetInsert_eq_insert]
      change finsetVol {p} ≤ finsetVol {v i}
      rw [finsetVol_singleton, finsetVol_singleton]
      have hvi : v i = onesVec := by simp [v, hi0]
      rw [hvi, hones_norm]
      rcases Finset.mem_insert.mp hpP with rfl | hp'
      · rw [hones_norm]
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp'
        rw [hscaledE_norm j]
    · have hones_in : onesVec ∈ prefixFinset v i := by
        refine mem_prefixFinset_iff.mpr ⟨⟨0, hk⟩, ?_, by simp [v]⟩
        exact Nat.pos_of_ne_zero hi0
      have hp_ne_ones : p ≠ onesVec := fun h ↦ hpnot (h ▸ hones_in)
      rcases Finset.mem_insert.mp hpP with rfl | hp'
      · exact absurd rfl hp_ne_ones
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hp'
      let idx_i : Fin k := ⟨i.val - 1, by omega⟩
      have hvi : v i = scaledE idx_i := by simp [v, hi0, idx_i]
      have hr_ge : idx_i.val ≤ r.val := by
        by_contra hlt
        push Not at hlt
        dsimp only [idx_i] at hlt
        have hr_in : scaledE r ∈ prefixFinset v i := by
          refine mem_prefixFinset_iff.mpr ⟨⟨r.val + 1, by omega⟩, ?_, ?_⟩
          · change r.val + 1 < i.val; omega
          · have hne : r.val + 1 ≠ 0 := Nat.succ_ne_zero _
            simp only [v, hne, ↓reduceDIte]
            exact congrArg scaledE (Fin.ext (by simp))
        exact hpnot hr_in
      let T : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) := coordSwapEquiv idx_i r
      have hT_ones : T onesVec = onesVec := by
        ext t; simp [T, coordSwapEquiv, onesVec]
      have hT_scaledE : ∀ q : Fin k, T (scaledE q) = scaledE (Equiv.swap idx_i r q) := by
        intro q
        ext t
        simp only [T, coordSwapEquiv, scaledE, map_smul, PiLp.smul_apply, smul_eq_mul,
          LinearIsometryEquiv.piLpCongrLeft_apply, single_apply_eq]
        simp [Pi.single_apply, Equiv.swap_apply_eq_iff]
      have hT_fix_pref : ∀ x ∈ prefixFinset v i, T x = x := by
        intro x hx
        obtain ⟨j, hji, rfl⟩ := mem_prefixFinset_iff.mp hx
        by_cases hj0 : j.val = 0
        · simp [v, hj0, hT_ones]
        · simp only [v, hj0, ↓reduceDIte, hT_scaledE]
          have hj_lt_i : j.val - 1 < idx_i.val := by
            have : j.val < i.val := hji
            dsimp only [idx_i]; omega
          have hne1 : (⟨j.val - 1, by omega⟩ : Fin k) ≠ idx_i := fun h ↦ by
            have := congrArg Fin.val h; dsimp only at this; omega
          have hne2 : (⟨j.val - 1, by omega⟩ : Fin k) ≠ r := fun h ↦ by
            have := congrArg Fin.val h; dsimp only at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      have hmap_eq :
          (finsetInsert (v i) (prefixFinset v i)).map ⟨T.toLinearIsometry, T.injective⟩ =
            finsetInsert (scaledE r) (prefixFinset v i) := by
        ext y
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk,
          LinearIsometryEquiv.coe_toLinearIsometry, mem_finsetInsert]
        constructor
        · rintro ⟨x, rfl | hx, rfl⟩
          · left; rw [hvi, hT_scaledE, Equiv.swap_apply_left]
          · right; rw [hT_fix_pref x hx]; exact hx
        · rintro (rfl | hy)
          · exact ⟨v i, Or.inl rfl, by rw [hvi, hT_scaledE, Equiv.swap_apply_left]⟩
          · exact ⟨y, Or.inr hy, hT_fix_pref y hy⟩
      have hvol_eq : finsetVol (finsetInsert (scaledE r) (prefixFinset v i)) =
          finsetVol (finsetInsert (v i) (prefixFinset v i)) := by
        rw [← hmap_eq]
        exact finsetVol_map_linearIsometry T.toLinearIsometry _
      exact le_of_eq hvol_eq
  -- Compute `finsetVol (rangeFinset v) = (√k)^(k - 1)` and swapped volume `= (√k)^k`.
  have hvol_V : finsetVol (rangeFinset v) = Real.sqrt k ^ (k - 1) := by
    rw [finsetVol_rangeFinset_of_injective hv_inj, parallelepipedVol_eq_abs_det_of_rows]
    let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun i j ↦ v i j)
    have hM_col : ∀ i : Fin k, M i lastIdx = if i = ⟨0, hk⟩ then 1 else 0 := by
      intro i
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, hk⟩ := Fin.ext hi0
        subst hi
        simp [M, v, onesVec]
      · have hne : i ≠ ⟨0, hk⟩ := fun h ↦ hi0 (congrArg Fin.val h)
        have hneq : lastIdx ≠ ⟨i.val - 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp [lastIdx] at this; omega
        simp [M, v, hi0, hne, scaledE, hneq]
    let σ₀ : Equiv.Perm (Fin k) :=
      { toFun := fun j ↦ if h : j.val + 1 < k then ⟨j.val + 1, h⟩ else ⟨0, hk⟩
        invFun := fun i ↦ if i.val = 0 then lastIdx else ⟨i.val - 1, by omega⟩
        left_inv := fun j ↦ by
          by_cases hj : j.val + 1 < k
          · simp only [hj, ↓reduceDIte]
            have hne0 : j.val + 1 ≠ 0 := Nat.succ_ne_zero _
            simp only [hne0, ↓reduceIte]
            exact Fin.ext (by simp)
          · simp only [hj, ↓reduceDIte, ↓reduceIte]
            exact Fin.ext (by dsimp [lastIdx]; omega)
        right_inv := fun i ↦ by
          by_cases hi : i.val = 0
          · have hnot : ¬ (lastIdx.val + 1 < k) := by dsimp [lastIdx]; omega
            simp only [hi, ↓reduceIte, hnot, ↓reduceDIte]
            exact Fin.ext hi.symm
          · have hlt : i.val - 1 + 1 < k := by omega
            simp only [hi, ↓reduceIte, hlt, ↓reduceDIte]
            exact Fin.ext (by dsimp only; omega) }
    have hM_term : ∀ σ : Equiv.Perm (Fin k),
        (∏ j : Fin k, M (σ j) j) = if σ = σ₀ then Real.sqrt k ^ (k - 1) else 0 := by
      intro σ
      by_cases hσ : σ = σ₀
      · subst hσ
        simp only [↓reduceIte]
        have hsplit : (∏ j : Fin k, M (σ₀ j) j) =
            M (σ₀ lastIdx) lastIdx * ∏ j ∈ Finset.univ.erase lastIdx, M (σ₀ j) j :=
          (Finset.mul_prod_erase Finset.univ (fun j ↦ M (σ₀ j) j) (Finset.mem_univ lastIdx)).symm
        rw [hsplit]
        have hlast_eq : σ₀ lastIdx = ⟨0, hk⟩ := by
          have hnot : ¬ (lastIdx.val + 1 < k) := by dsimp [lastIdx]; omega
          simp [σ₀, hnot]
        have hlast_val : M (σ₀ lastIdx) lastIdx = 1 := by
          rw [hlast_eq, hM_col]; simp
        have hrest : ∀ j ∈ Finset.univ.erase lastIdx, M (σ₀ j) j = Real.sqrt k := by
          intro j hj
          have hjne : j ≠ lastIdx := Finset.ne_of_mem_erase hj
          have hjlt : j.val + 1 < k := by
            have := j.isLt
            have hne' : j.val ≠ k - 1 := fun h ↦ hjne (Fin.ext h)
            omega
          have hσj : σ₀ j = ⟨j.val + 1, hjlt⟩ := by simp [σ₀, hjlt]
          have hσj_ne0 : (σ₀ j).val ≠ 0 := by rw [hσj]; exact Nat.succ_ne_zero _
          have hidx_eq : (⟨(σ₀ j).val - 1, by omega⟩ : Fin k) = j := by
            apply Fin.ext
            change (σ₀ j).val - 1 = j.val
            rw [hσj]
            simp
          change v (σ₀ j) j = Real.sqrt k
          have hv_eq : v (σ₀ j) = scaledE j := by
            simp only [v, hσj_ne0, ↓reduceDIte]
            exact congrArg scaledE hidx_eq
          rw [hv_eq]
          simp [scaledE]
        rw [hlast_val, one_mul, Finset.prod_congr rfl hrest, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ lastIdx), Finset.card_fin]
      · simp only [hσ, ↓reduceIte]
        have hex : ∃ j : Fin k, M (σ j) j = 0 := by
          by_contra hall
          push Not at hall
          apply hσ
          ext j
          by_cases hj : j = lastIdx
          · subst hj
            have hnz := hall lastIdx
            rw [hM_col] at hnz
            have h0 : σ lastIdx = ⟨0, hk⟩ := by
              by_contra hne; simp [hne] at hnz
            have hσ0_last : σ₀ lastIdx = ⟨0, hk⟩ := by
              have hnot : ¬ (lastIdx.val + 1 < k) := by dsimp [lastIdx]; omega
              simp [σ₀, hnot]
            rw [h0, hσ0_last]
          · have hnz := hall j
            have h0 : σ lastIdx = ⟨0, hk⟩ := by
              have hnzL := hall lastIdx
              rw [hM_col] at hnzL
              by_contra hne; simp [hne] at hnzL
            have hσj_ne0 : (σ j).val ≠ 0 := by
              intro hval0
              have hEq : σ j = σ lastIdx := by rw [h0]; exact Fin.ext hval0
              exact hj (σ.injective hEq)
            simp only [M, Matrix.of_apply, v, hσj_ne0, ↓reduceDIte, scaledE, PiLp.smul_apply,
              smul_eq_mul, single_apply_eq] at hnz
            have hEq : j = ⟨(σ j).val - 1, by omega⟩ := by
              by_contra hne
              simp [hne] at hnz
            have hjlt : j.val + 1 < k := by
              have := j.isLt
              have hne' : j.val ≠ k - 1 := fun h ↦ hj (Fin.ext h)
              omega
            have hσ0j : (σ₀ j).val = j.val + 1 := by simp [σ₀, hjlt]
            have hval_j : j.val = (σ j).val - 1 := congrArg Fin.val hEq
            omega
        obtain ⟨j, hj0⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ j) hj0
    have hdet : M.det = (Equiv.Perm.sign σ₀ : ℝ) * Real.sqrt k ^ (k - 1) := by
      rw [Matrix.det_apply]
      calc ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ j : Fin k, M (σ j) j
          = ∑ σ : Equiv.Perm (Fin k),
              if σ = σ₀ then (Equiv.Perm.sign σ₀ : ℝ) * Real.sqrt k ^ (k - 1) else 0 := by
              refine Finset.sum_congr rfl fun σ _ ↦ ?_
              rw [hM_term σ, Units.smul_def, zsmul_eq_mul]
              split_ifs with hσ
              · subst hσ; rfl
              · ring
        _ = (Equiv.Perm.sign σ₀ : ℝ) * Real.sqrt k ^ (k - 1) := by simp
    rw [hdet, abs_mul, abs_of_pos (pow_pos hsqrt_pos (k - 1))]
    have hsign : |(Equiv.Perm.sign σ₀ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h <;> simp [h]
    rw [hsign, one_mul]
  -- Compute swapped volume `finsetVol (swapFinset (rangeFinset v) (v 0) v_next) = (√k)^k`.
  have hswap_eq : swapFinset (rangeFinset v) (v ⟨0, hk⟩) v_next = rangeFinset scaledE := by
    ext x
    simp only [mem_swapFinset_iff, mem_rangeFinset_iff]
    have hv0 : v ⟨0, hk⟩ = onesVec := by simp [v]
    rw [hv0]
    constructor
    · rintro (rfl | ⟨hne, ⟨i, rfl⟩⟩)
      · exact ⟨lastIdx, rfl⟩
      · have hi0 : i.val ≠ 0 := fun h ↦ hne (by simp [v, h])
        exact ⟨⟨i.val - 1, by omega⟩, by simp [v, hi0]⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j = lastIdx
      · left; rw [hj]
      · right
        refine ⟨(hones_ne_scaledE j).symm, ⟨⟨j.val + 1, ?_⟩, ?_⟩⟩
        · have := j.isLt
          have hne' : j.val ≠ k - 1 := fun h ↦ hj (Fin.ext h)
          omega
        · simp [v]
  have hvol_swap : finsetVol (swapFinset (rangeFinset v) (v ⟨0, hk⟩) v_next) = Real.sqrt k ^ k := by
    rw [hswap_eq, finsetVol_rangeFinset_of_injective hscaledE_inj,
      parallelepipedVol_smul (Real.sqrt k) hsqrt_pos.le
        (fun j : Fin k ↦ EuclideanSpace.single j (1 : ℝ)),
      InnerProductSpace.parallelepipedVol_eq_one_of_orthonormal (orthonormal_single_one k), mul_one]
  refine ⟨P, v, v_next, hP_card, hgreedy, hvnext_mem, hvnext_not, ?_, ?_⟩
  · rw [hvol_V]
    exact pow_pos hsqrt_pos (k - 1)
  · rw [hvol_swap, hvol_V]
    have hpow : Real.sqrt k ^ k = Real.sqrt k ^ (k - 1) * Real.sqrt k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hpow, mul_div_cancel_left₀ _ (pow_ne_zero _ hsqrt_pos.ne')]

end TightnessLowerBound

/-! ### Remark 11: Asymptotic Comparison with `2^k √(k!)` -/

/-- Remark 11 (`main.tex:525-528`): for every `k ≥ 1` (and in particular for `k ≥ 7`),
`∏ i ∈ Icc 2 k, (1 + √i) < 2^k * √(k!)`. -/
theorem prod_one_add_sqrt_lt_two_pow_mul_sqrt_factorial {k : ℕ} (hk : 1 ≤ k) :
    ∏ i ∈ Finset.Icc 2 k, (1 + Real.sqrt i) < (2 : ℝ) ^ k * Real.sqrt (Nat.factorial k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 2 m := by simp
    rw [hIcc, Finset.prod_insert hnot]
    have hstep : 1 + Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        norm_cast
        omega
      linarith
    have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.Icc 2 m, (1 + Real.sqrt i) :=
      Finset.prod_nonneg fun i _ ↦ by positivity
    calc (1 + Real.sqrt ((m + 1 : ℕ) : ℝ)) * ∏ i ∈ Finset.Icc 2 m, (1 + Real.sqrt i)
        ≤ (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) * ∏ i ∈ Finset.Icc 2 m, (1 + Real.sqrt i) :=
          mul_le_mul_of_nonneg_right hstep hprod_nonneg
      _ < (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ m * Real.sqrt (Nat.factorial m)) :=
          mul_lt_mul_of_pos_left ih (by positivity)
      _ = (2 : ℝ) ^ (m + 1) * (Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt (Nat.factorial m)) := by
          rw [pow_succ]; ring
      _ = (2 : ℝ) ^ (m + 1) * Real.sqrt (Nat.factorial (m + 1)) := by
          rw [← Real.sqrt_mul (by positivity), Nat.factorial_succ, Nat.cast_mul]

/-! ### Intended-Domain Non-Vacuity Witness for Theorem 2 -/

/-- Concrete non-degenerate joint-hypothesis witness for `local_search_composable_coreset`
(Theorem 2) in `ℝ²` with `m = 2`, `k = 2`, `ε = 1 / 2`, using non-orthogonal point sets
of cardinality `3 > k` where local search produces non-orthogonal bases of positive volume. -/
theorem local_search_composable_coreset_witness :
    ∃ (P C : Fin 2 → Finset (EuclideanSpace ℝ (Fin 2))),
      (∀ i : Fin 2, (P i).card = 3) ∧
      (∀ i : Fin 2, IsLocalSearchOutput (P i) (C i) 2 (1 / 2 : ℝ)) ∧
      (∀ i : Fin 2, 0 < maxDet 2 (P i)) ∧
      0 < maxDet 2 (finsetBiUnion C) := by
  classical
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let e2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have h01 : e0 ≠ e1 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
    simp [e0, e1] at this
  have h02 : e0 ≠ e2 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [e0, e2] at this
  have h12 : e1 ≠ e2 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
    simp [e1, e2] at this
  let P0 : Finset (EuclideanSpace ℝ (Fin 2)) := {e0, e1, e2}
  let C0 : Finset (EuclideanSpace ℝ (Fin 2)) := {e0, e1}
  have hP0_card : P0.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hC0_card : C0.card = 2 := Finset.card_pair h01
  have hC0_sub : C0 ⊆ P0 := by
    intro x hx
    simp only [C0, P0, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hvol2 : ∀ a b : EuclideanSpace ℝ (Fin 2), a ≠ b →
      finsetVol ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) = |a 0 * b 1 - a 1 * b 0| := by
    intro a b hab
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![a, b]
    have hfinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hab
      · exact absurd hij.symm hab
      · rfl
    have hrf : rangeFinset f = {a, b} := by
      ext x
      simp only [mem_rangeFinset_iff, Fin.exists_fin_two, f, Matrix.cons_val_zero,
        Matrix.cons_val_one, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
    rw [← hrf, finsetVol_rangeFinset_of_injective hfinj, parallelepipedVol_eq_abs_det_of_rows,
      Matrix.det_fin_two]
    simp [f]
  have hvol_01 : finsetVol C0 = 4 := by
    rw [hvol2 e0 e1 h01]
    simp [e0, e1]
    norm_num
  have hvol_02 : finsetVol ({e0, e2} : Finset (EuclideanSpace ℝ (Fin 2))) = 0 := by
    rw [hvol2 e0 e2 h02]
    simp [e0, e2]
  have hvol_12 : finsetVol ({e1, e2} : Finset (EuclideanSpace ℝ (Fin 2))) = 2 := by
    rw [hvol2 e1 e2 h12]
    simp [e1, e2]
  have hgreedy0 : IsGreedyOutput P0 C0 2 := by
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e1, e0]
    have hvinj : Function.Injective v := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij h01.symm
      · exact absurd hij h01
      · rfl
    have hvr : rangeFinset v = C0 := by
      ext x
      simp only [mem_rangeFinset_iff, Fin.exists_fin_two, v, Matrix.cons_val_zero,
        Matrix.cons_val_one, C0, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rintro (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl rfl
    rw [isGreedyOutput_iff]
    refine ⟨v, ?_, hvr.symm⟩
    rw [isGreedySeq_iff]
    refine ⟨?_, hvinj, ?_⟩
    · intro i; fin_cases i <;> simp [v, P0]
    · intro i p hpP hpnot
      fin_cases i
      · dsimp only
        have hpref : prefixFinset v 0 = ∅ := by ext x; simp [mem_prefixFinset_iff]
        rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hpref, finsetInsert_eq_insert,
          finsetInsert_eq_insert]
        change finsetVol {p} ≤ finsetVol {v 0}
        rw [finsetVol_singleton, finsetVol_singleton]
        have he1_norm : ‖e1‖ = Real.sqrt 5 := by
          rw [EuclideanSpace.norm_eq]; simp [e1]; norm_num
        have he0_norm : ‖e0‖ = 2 := by
          rw [EuclideanSpace.norm_eq]; simp [e0]
        have he2_norm : ‖e2‖ = 1 := by
          rw [EuclideanSpace.norm_eq]; simp [e2]
        simp only [v, Matrix.cons_val_zero, he1_norm]
        simp only [P0, Finset.mem_insert, Finset.mem_singleton] at hpP
        rcases hpP with rfl | rfl | rfl
        · rw [he0_norm, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        · rw [he1_norm]
        · rw [he2_norm, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      · dsimp only
        have hpref : prefixFinset v 1 = {e1} := by
          ext x
          simp only [mem_prefixFinset_iff, Fin.exists_fin_two, Finset.mem_singleton, v]
          constructor
          · rintro (⟨_, rfl⟩ | ⟨h, _⟩)
            · rfl
            · exact absurd h (lt_irrefl _)
          · rintro rfl; exact Or.inl ⟨by decide, rfl⟩
        rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hpref, finsetInsert_eq_insert,
          finsetInsert_eq_insert]
        simp only [v, Matrix.cons_val_one, Matrix.cons_val_zero]
        have hpair : insert e0 ({e1} : Finset (EuclideanSpace ℝ (Fin 2))) = C0 := rfl
        rw [hpair, hvol_01]
        simp only [P0, Finset.mem_insert, Finset.mem_singleton] at hpP
        rcases hpP with rfl | rfl | rfl
        · rw [hpair, hvol_01]
        · exfalso
          rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hpref] at hpnot
          exact hpnot (Finset.mem_singleton_self e1)
        · have hpair2 : insert e2 ({e1} : Finset (EuclideanSpace ℝ (Fin 2))) = {e1, e2} := by
            ext x; simp [or_comm]
          rw [hpair2, hvol_12]
          norm_num
  have hloc0 : IsLocallyOptimal P0 C0 2 (1 / 2 : ℝ) := by
    rw [isLocallyOptimal_iff]
    refine ⟨hC0_sub, hC0_card, fun u hu w hwP hwC ↦ ?_⟩
    have hw_eq : w = e2 := by
      simp only [P0, C0, Finset.mem_insert, Finset.mem_singleton] at hwP hwC
      rcases hwP with rfl | rfl | rfl
      · exact absurd (Or.inl rfl) hwC
      · exact absurd (Or.inr rfl) hwC
      · rfl
    subst hw_eq
    rw [swapFinset_eq_insert_erase, hvol_01]
    simp only [C0, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · have hswap : insert e2 (C0.erase e0) = {e1, e2} := by
        ext x
        simp only [C0, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨hne, rfl | rfl⟩)
          · exact Or.inr rfl
          · exact absurd rfl hne
          · exact Or.inl rfl
        · rintro (rfl | rfl)
          · exact Or.inr ⟨h01.symm, Or.inr rfl⟩
          · exact Or.inl rfl
      rw [hswap, hvol_12]; norm_num
    · have hswap : insert e2 (C0.erase e1) = {e0, e2} := by
        ext x
        simp only [C0, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨hne, rfl | rfl⟩)
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact absurd rfl hne
        · rintro (rfl | rfl)
          · exact Or.inr ⟨h01, Or.inl rfl⟩
          · exact Or.inl rfl
      rw [hswap, hvol_02]; norm_num
  have hLS0 : IsLocalSearchOutput P0 C0 2 (1 / 2 : ℝ) :=
    isLocalSearchOutput_iff.mpr ⟨C0, hgreedy0, Relation.ReflTransGen.refl, hloc0⟩
  have hdet0 : 0 < maxDet 2 P0 := by
    have hle := finsetDet_le_maxDet hC0_sub hC0_card
    rw [finsetDet_eq_sq, hvol_01] at hle
    linarith
  refine ⟨fun _ ↦ P0, fun _ ↦ C0, fun _ ↦ hP0_card, fun _ ↦ hLS0, fun _ ↦ hdet0, ?_⟩
  have hsub : C0 ⊆ finsetBiUnion (fun _ : Fin 2 ↦ C0) :=
    subset_finsetBiUnion (fun _ : Fin 2 ↦ C0) 0
  have hle := finsetDet_le_maxDet hsub hC0_card
  rw [finsetDet_eq_sq, hvol_01] at hle
  linarith

end Papers.arxiv_2309_15286
