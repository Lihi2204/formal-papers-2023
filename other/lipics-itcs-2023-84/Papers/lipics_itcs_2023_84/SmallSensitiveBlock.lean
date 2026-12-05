module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shachar Lovett and Jiapeng Zhang, "Fractional
   Certificates for Bounded Functions", lipics-itcs-2023-84, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.84. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_84.IntegralityGap
public import Papers.lipics_itcs_2023_84.TalagrandCube
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small Sensitive Blocks for Bounded Functions

This module formalizes Section 4 of "Fractional Certificates for Bounded Functions"
(`lipics-itcs-2023-84`):

* **Lemma 28** (`inv_fcEpsAt_le_lInftyDistConv`): if `|f(x) - f(y)| ≥ ε` on `Y`, then
  `d_∞(x, conv(Y)) ≥ 1 / FC_ε(f, x)`.
* **Lemma 29** (`sqrt_mul_lInftyDistConv_le_l2DistConv`): for `(r, ε)`-insensitive sets `Z`
  whose `r`-neighborhoods lie in `Y`, `√r * d_∞(x, conv(Y)) ≤ d_2(x, conv(Z))`.
* **Claim 30** (`cubeVar_le_of_prob_ge` & two-sided tail lower bounds): if `X : {0, 1}^n → [0, 1]`
  satisfies `Pr[X ≥ 𝔼[X] + a] ≤ b`, then `Var[X] ≤ 2 * (a + b)`.
* **Theorem 27 / Theorem 3**: bounded functions with `Var[f] ≥ 9 * ε` have at least `ε * 2^n`
  points that are `(r, ε)`-sensitive for `r = ⌈4 * FC_ε(f)^2 * log(2 / ε^2)⌉`.
* **Corollary 4**: bounded degree-`d` functions (`n ≥ 2`) have at least `ε * 2^n` points that are
  `(poly(d, log n, 1/ε), ε)`-sensitive.
-/

public section

namespace Papers.lipics_itcs_2023_84

open Cslib Cslib.BitString Cslib.QueryComplexity Finset
open scoped BigOperators

/-! ## Helper: Flipping Coordinates Differing Between `x` and `y` -/

private def diffBlock {n : ℕ} (x y : BitString n) : Block n :=
  Finset.univ.filter fun i => x i ≠ y i

private theorem flipBlock_diffBlock {n : ℕ} (x y : BitString n) :
    flipBlock (diffBlock x y) x = y := by
  funext i
  by_cases h : x i = y i
  · have hnot : i ∉ diffBlock x y := by simp [diffBlock, h]
    rw [flipBlock_apply_of_notMem hnot, h]
  · have hmem : i ∈ diffBlock x y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [flipBlock_apply_of_mem hmem]
    cases hx : x i <;> cases hy : y i <;> simp_all

/-! ## Lemma 28: Fractional Certificate Lower Bound on `L_∞` Distance -/

/-- **Lemma 28**: If `Y ⊆ {0, 1}^n` is nonempty and `|f(x) - f(y)| ≥ ε` for all `y ∈ Y` (with
`ε > 0`), then `d_∞(x, conv(Y)) ≥ 1 / FC_ε(f, x)` (for all `u ∈ conv(Y)` and hence the infimum). -/
theorem inv_fcEpsAt_le_norm_sub_of_mem_convexHull {n : ℕ} (f : BitString n → ℝ) {ε : ℝ}
    (hε : 0 < ε) (x : BitString n) {Y : Finset (BitString n)} (hY : Y.Nonempty)
    (hdiff : ∀ y ∈ Y, ε ≤ |f x - f y|) :
    ∀ u ∈ convexHull ℝ (bitVec '' (Y : Set (BitString n))),
      (fcEpsAt f ε x)⁻¹ ≤ ‖bitVec x - u‖ := by
  classical
  rcases hY with ⟨y₀, hy₀⟩
  have hB₀ : diffBlock x y₀ ∈ sensBlocksEps f ε x := by
    rw [mem_sensBlocksEps, flipBlock_diffBlock, abs_sub_comm]
    exact hdiff y₀ hy₀
  have hS : (sensBlocksEps f ε x).Nonempty := ⟨diffBlock x y₀, hB₀⟩
  have hn : 0 < n := pos_of_mem_sensBlocksEps_nonempty hε hS
  obtain ⟨v, _, π, hv0, _, _, hπ_dist, hπ_cov, _, hpC⟩ :=
    exists_optimal_smooth_cover hn hS
  have hvpos : 0 < v := by
    have h := inv_card_le_pCover hn hS (empty_notMem_sensBlocksEps hε x)
    rw [hpC] at h
    exact lt_of_lt_of_le (by positivity) h
  have hinv_fc : (fcEpsAt f ε x)⁻¹ = v := by
    rw [fcEpsAt_eq_of_nonempty hS, hpC, inv_inv]
  rw [hinv_fc]
  let L : (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun u => ∑ i : Fin n, π i * (if x i then 1 - u i else u i)
      linear :=
        { toFun := fun u => ∑ i : Fin n, π i * (if x i then -u i else u i)
          map_add' := fun u w => by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            cases x i <;> simp <;> ring
          map_smul' := fun r u => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            cases x i <;> simp <;> ring }
      map_vadd' := fun p v => by
        rw [vadd_eq_add, vadd_eq_add]
        change (∑ i : Fin n, π i * (if x i then 1 - (v + p) i else (v + p) i)) =
          (∑ i : Fin n, π i * (if x i then -(v i) else v i)) +
            ∑ i : Fin n, π i * (if x i then 1 - p i else p i)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases x i <;> simp <;> ring }
  have hconv_L : convexHull ℝ (bitVec '' (Y : Set (BitString n))) ⊆ {u | v ≤ L u} := by
    refine convexHull_min ?_ ((convex_Ici v).affine_preimage L)
    rintro _ ⟨z, hz, rfl⟩
    change v ≤ L (bitVec z)
    have hBz : diffBlock x z ∈ sensBlocksEps f ε x := by
      rw [mem_sensBlocksEps, flipBlock_diffBlock, abs_sub_comm]
      exact hdiff z hz
    have hcov := hπ_cov (diffBlock x z) hBz
    refine hcov.trans_eq ?_
    have hfilt : (Finset.univ.filter fun i : Fin n => x i ≠ z i) = diffBlock x z := rfl
    calc
      ∑ i ∈ diffBlock x z, π i
          = ∑ i : Fin n, if x i ≠ z i then π i else 0 := by
            rw [diffBlock, Finset.sum_filter]
      _ = ∑ i : Fin n, π i * (if x i then 1 - bitVec z i else bitVec z i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            cases hx : x i <;> cases hz' : z i <;> simp [bitVec_apply, hz']
  have hconv_box : convexHull ℝ (bitVec '' (Y : Set (BitString n))) ⊆
      {u : Fin n → ℝ | ∀ i : Fin n, u i ∈ Set.Icc (0 : ℝ) 1} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨z, _, rfl⟩ i
      cases hz : z i <;> simp [bitVec_apply, hz]
    · intro u hu w hw a b ha hb hab i
      have hui := hu i
      have hwi := hw i
      simp only [Set.mem_Icc, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hui hwi ⊢
      exact ⟨by nlinarith [hui.1, hwi.1], by nlinarith [hui.2, hwi.2]⟩
  intro u hu
  have hLu : v ≤ L u := hconv_L hu
  have hu_box := hconv_box hu
  have hnorm_coord : ∀ i : Fin n,
      (if x i then 1 - u i else u i) ≤ ‖bitVec x - u‖ := by
    intro i
    have hci : ‖(bitVec x - u) i‖ ≤ ‖bitVec x - u‖ := norm_le_pi_norm (bitVec x - u) i
    have hi_box := hu_box i
    cases hx : x i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub : ‖(bitVec x - u) i‖ = u i := by
        simp [bitVec_apply, hx, Real.norm_eq_abs, abs_of_nonneg hi_box.1]
      exact hsub ▸ hci
    · simp only [↓reduceIte]
      have hsub : ‖(bitVec x - u) i‖ = 1 - u i := by
        simp [bitVec_apply, hx, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hi_box.2)]
      exact hsub ▸ hci
  calc
    v ≤ L u := hLu
    _ = ∑ i : Fin n, π i * (if x i then 1 - u i else u i) := rfl
    _ ≤ ∑ i : Fin n, π i * ‖bitVec x - u‖ := by
          refine Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hnorm_coord i) (hπ_dist.1 i)
    _ = (∑ i : Fin n, π i) * ‖bitVec x - u‖ := by rw [← Finset.sum_mul]
    _ = ‖bitVec x - u‖ := by rw [hπ_dist.2.1, one_mul]

/-- **Lemma 28 (infimum form)**: `1 / FC_ε(f, x) ≤ d_∞(x, conv(Y))`. -/
theorem inv_fcEpsAt_le_lInftyDistConv {n : ℕ} (f : BitString n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : BitString n) {Y : Finset (BitString n)} (hY : Y.Nonempty)
    (hdiff : ∀ y ∈ Y, ε ≤ |f x - f y|) :
    (fcEpsAt f ε x)⁻¹ ≤ lInftyDistConv x Y := by
  let K := convexHull ℝ (bitVec '' (Y : Set (BitString n)))
  have hK : K.Nonempty :=
    ⟨bitVec hY.choose, subset_convexHull _ _ ⟨hY.choose, hY.choose_spec, rfl⟩⟩
  have : Nonempty K := hK.to_subtype
  refine le_ciInf fun u => ?_
  exact inv_fcEpsAt_le_norm_sub_of_mem_convexHull f hε x hY hdiff u.1 u.2

/-! ## Lemma 29: Bootstrapping `L_∞` to `L_2` via Insensitive Neighborhoods -/

private theorem lInftyDistConv_nonneg {n : ℕ} (x : BitString n) (Y : Finset (BitString n))
    (hY : Y.Nonempty) : 0 ≤ lInftyDistConv x Y := by
  let K := convexHull ℝ (bitVec '' (Y : Set (BitString n)))
  have hK : K.Nonempty :=
    ⟨bitVec hY.choose, subset_convexHull _ _ ⟨hY.choose, hY.choose_spec, rfl⟩⟩
  have : Nonempty K := hK.to_subtype
  exact le_ciInf fun u => norm_nonneg _

/-- Core inductive form of **Lemma 29**: for any `m : ℕ` and nonempty `Z ⊆ {0, 1}^n` such that
every `z ∈ Z` remains in `Y` after flipping any block of size `≤ m`,
`m * d_∞(x, conv(Y))^2 ≤ d_2(x, conv(Z))^2`. -/
theorem nat_mul_sq_lInftyDistConv_le_l2DistSqConv :
    ∀ (m : ℕ) {n : ℕ} (x : BitString n) (Y Z : Finset (BitString n)),
      Z.Nonempty →
      (∀ z ∈ Z, ∀ B : Block n, #B ≤ m → flipBlock B z ∈ Y) →
      (m : ℝ) * (lInftyDistConv x Y) ^ 2 ≤ l2DistSqConv x Z := by
  intro m
  induction m with
  | zero =>
    intro n x Y Z hZ _
    simpa using l2DistSqConv_nonneg x Z hZ
  | succ m ih =>
    intro n x Y Z hZ hZ_closed
    classical
    let Z' : Finset (BitString n) :=
      Finset.univ.filter fun z' => ∃ z ∈ Z, ∃ B : Block n, #B ≤ 1 ∧ z' = flipBlock B z
    have hZ_sub_Z' : Z ⊆ Z' := fun z hz =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, ∅, by simp, by simp⟩
    have hZ'_ne : Z'.Nonempty := hZ.mono hZ_sub_Z'
    have hZ'_closed : ∀ z' ∈ Z', ∀ B' : Block n, #B' ≤ m → flipBlock B' z' ∈ Y := by
      intro z' hz' B' hB'
      rcases Finset.mem_filter.mp hz' with ⟨_, z, hz, B₁, hB₁, rfl⟩
      have hflip : flipBlock B' (flipBlock B₁ z) = flipBlock (symmDiff B' B₁) z := by
        funext ℓ
        by_cases h1 : ℓ ∈ B' <;> by_cases h2 : ℓ ∈ B₁
        · rw [flipBlock_apply_of_mem h1, flipBlock_apply_of_mem h2, Bool.not_not,
            flipBlock_apply_of_notMem (by simp [mem_symmDiff, h1, h2])]
        · rw [flipBlock_apply_of_mem h1, flipBlock_apply_of_notMem h2,
            flipBlock_apply_of_mem (by simp [mem_symmDiff, h1, h2])]
        · rw [flipBlock_apply_of_notMem h1, flipBlock_apply_of_mem h2,
            flipBlock_apply_of_mem (by simp [mem_symmDiff, h1, h2])]
        · rw [flipBlock_apply_of_notMem h1, flipBlock_apply_of_notMem h2,
            flipBlock_apply_of_notMem (by simp [mem_symmDiff, h1, h2])]
      rw [hflip]
      refine hZ_closed z hz (symmDiff B' B₁) ?_
      have hcard : #(symmDiff B' B₁) ≤ #B' + #B₁ :=
        (Finset.card_le_card symmDiff_subset_union).trans (Finset.card_union_le B' B₁)
      omega
    have hZ_sub_Y : Z ⊆ Y := fun z hz => by
      simpa using hZ_closed z hz ∅ (Nat.zero_le _)
    have hY_ne : Y.Nonempty := hZ.mono hZ_sub_Y
    have hm_ih : (m : ℝ) * (lInftyDistConv x Y) ^ 2 ≤ l2DistSqConv x Z' :=
      ih x Y Z' hZ'_ne hZ'_closed
    set p : ℝ := lInftyDistConv x Y
    have hp0 : 0 ≤ p := lInftyDistConv_nonneg x Y hY_ne
    let K := convexHull ℝ (bitVec '' (Z : Set (BitString n)))
    let K' := convexHull ℝ (bitVec '' (Z' : Set (BitString n)))
    let KY := convexHull ℝ (bitVec '' (Y : Set (BitString n)))
    have hK_ne : K.Nonempty :=
      ⟨bitVec hZ.choose, subset_convexHull _ _ ⟨hZ.choose, hZ.choose_spec, rfl⟩⟩
    have hK'_ne : K'.Nonempty :=
      ⟨bitVec hZ'_ne.choose, subset_convexHull _ _ ⟨hZ'_ne.choose, hZ'_ne.choose_spec, rfl⟩⟩
    have hK_sub_KY : K ⊆ KY := convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hZ_sub_Y))
    have step : ∀ u ∈ K, ∃ v ∈ K',
        ∑ j : Fin n, (bitVec x j - v j) ^ 2 ≤ (∑ j : Fin n, (bitVec x j - u j) ^ 2) - p ^ 2 := by
      intro u hu
      have huY : u ∈ KY := hK_sub_KY hu
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hp0_eq : p = 0 := by
          have : ‖bitVec x - u‖ = 0 := by
            rw [norm_eq_zero]
            funext i
            exact i.elim0
          have hle : p ≤ ‖bitVec x - u‖ := by
            have : Nonempty KY := ⟨⟨u, huY⟩⟩
            have hbdd : BddBelow (Set.range fun y : KY => ‖bitVec x - y.1‖) :=
              ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩
            exact ciInf_le hbdd ⟨u, huY⟩
          linarith
        refine ⟨u, convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hZ_sub_Z')) hu, ?_⟩
        rw [hp0_eq]
        simp
      · have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
        have hpu : p ≤ ‖bitVec x - u‖ := by
          have : Nonempty KY := ⟨⟨u, huY⟩⟩
          have hbdd : BddBelow (Set.range fun y : KY => ‖bitVec x - y.1‖) :=
            ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩
          exact ciInf_le hbdd ⟨u, huY⟩
        have hexists_coord : ∃ i₀ : Fin n, p ≤ |bitVec x i₀ - u i₀| := by
          let M : ℝ := (Finset.univ.image fun i : Fin n => |bitVec x i - u i|).max'
            (Finset.image_nonempty.mpr Finset.univ_nonempty)
          have hM0 : 0 ≤ M := by
            have h0 := Finset.le_max'
              (Finset.univ.image fun i : Fin n => |bitVec x i - u i|)
              (|bitVec x ⟨0, hn_pos⟩ - u ⟨0, hn_pos⟩|)
              (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            exact (abs_nonneg _).trans h0
          have hnorm_le_M : ‖bitVec x - u‖ ≤ M := by
            refine (pi_norm_le_iff_of_nonneg hM0).mpr fun i => ?_
            have hi : |bitVec x i - u i| ≤ M := Finset.le_max'
              (Finset.univ.image fun j : Fin n => |bitVec x j - u j|)
              (|bitVec x i - u i|) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
            simpa only [Pi.sub_apply, Real.norm_eq_abs] using hi
          have hmem_max := Finset.max'_mem
            (Finset.univ.image fun i : Fin n => |bitVec x i - u i|)
            (Finset.image_nonempty.mpr Finset.univ_nonempty)
          rcases Finset.mem_image.mp hmem_max with ⟨i₀, _, hi₀⟩
          exact ⟨i₀, hpu.trans (hnorm_le_M.trans_eq hi₀.symm)⟩
        obtain ⟨i₀, hi₀⟩ := hexists_coord
        let T : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
          { toFun := fun w => Function.update w i₀ (bitVec x i₀)
            linear :=
              { toFun := fun w => Function.update w i₀ 0
                map_add' := fun w₁ w₂ => by
                  funext j
                  by_cases hj : j = i₀ <;> simp [hj]
                map_smul' := fun r w => by
                  funext j
                  by_cases hj : j = i₀ <;> simp [hj] }
            map_vadd' := fun w₁ w₂ => by
              funext j
              by_cases hj : j = i₀ <;> simp [hj] }
        have hTK : T '' K ⊆ K' := by
          rw [AffineMap.image_convexHull]
          refine convexHull_min ?_ (convex_convexHull _ _)
          rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          by_cases hzi : z i₀ = x i₀
          · have hEq : T (bitVec z) = bitVec z := by
              funext j
              by_cases hj : j = i₀
              · subst hj; simp [T, bitVec_apply, hzi]
              · simp [T, hj]
            rw [hEq]
            exact subset_convexHull _ _ ⟨z, hZ_sub_Z' hz, rfl⟩
          · have hmem : flipBlock {i₀} z ∈ Z' :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, {i₀}, by simp, rfl⟩
            have hEq : T (bitVec z) = bitVec (flipBlock {i₀} z) := by
              funext j
              by_cases hj : j = i₀
              · subst hj
                have hfl : flipBlock {j} z j = !(z j) :=
                  flipBlock_apply_of_mem (Finset.mem_singleton_self j)
                change Function.update (bitVec z) j (bitVec x j) j = bitVec (flipBlock {j} z) j
                rw [Function.update_self, bitVec_apply, bitVec_apply, hfl]
                cases hx : x j <;> cases hz' : z j <;> simp_all
              · simp [T, hj]
            rw [hEq]
            exact subset_convexHull _ _ ⟨flipBlock {i₀} z, hmem, rfl⟩
        refine ⟨T u, hTK ⟨u, hu, rfl⟩, ?_⟩
        have hsum_eq : (∑ j : Fin n, (bitVec x j - T u j) ^ 2) + (bitVec x i₀ - u i₀) ^ 2 =
            ∑ j : Fin n, (bitVec x j - u j) ^ 2 := by
          rw [← Finset.add_sum_erase Finset.univ (fun j => (bitVec x j - T u j) ^ 2)
            (Finset.mem_univ i₀)]
          rw [← Finset.add_sum_erase Finset.univ (fun j => (bitVec x j - u j) ^ 2)
            (Finset.mem_univ i₀)]
          have hzero : (bitVec x i₀ - T u i₀) ^ 2 = 0 := by simp [T]
          have hrest : ∑ j ∈ Finset.univ.erase i₀, (bitVec x j - T u j) ^ 2 =
              ∑ j ∈ Finset.univ.erase i₀, (bitVec x j - u j) ^ 2 := by
            refine Finset.sum_congr rfl fun j hj => ?_
            simp [T, (Finset.mem_erase.mp hj).1]
          rw [hzero, zero_add, hrest, add_comm]
        have hsq : p ^ 2 ≤ (bitVec x i₀ - u i₀) ^ 2 := by
          have h := pow_le_pow_left₀ hp0 hi₀ 2
          simpa [sq_abs] using h
        linarith
    have hstep_inf : l2DistSqConv x Z' + p ^ 2 ≤ l2DistSqConv x Z := by
      have : Nonempty K := hK_ne.to_subtype
      refine le_ciInf fun u => ?_
      obtain ⟨v, hv, hvu⟩ := step u.1 u.2
      have hbdd' : BddBelow
          (Set.range fun w : K' => ∑ j : Fin n, (bitVec x j - w.1 j) ^ 2) :=
        ⟨0, by rintro _ ⟨w, rfl⟩; exact Finset.sum_nonneg fun _ _ => sq_nonneg _⟩
      have hv_inf : l2DistSqConv x Z' ≤ ∑ j : Fin n, (bitVec x j - v j) ^ 2 :=
        ciInf_le hbdd' ⟨v, hv⟩
      linarith
    have hm_ih_p : (m : ℝ) * p ^ 2 ≤ l2DistSqConv x Z' := hm_ih
    calc
      ((m + 1 : ℕ) : ℝ) * p ^ 2 = (m : ℝ) * p ^ 2 + p ^ 2 := by push_cast; ring
      _ ≤ l2DistSqConv x Z' + p ^ 2 := by linarith [hm_ih_p]
      _ ≤ l2DistSqConv x Z := hstep_inf

/-- **Lemma 29 (square-root form)**: if every `z ∈ Z` stays in `Y` after flipping at most `r`
coordinates (`r : ℕ`), then `√r * d_∞(x, conv(Y)) ≤ d_2(x, conv(Z))`. -/
theorem sqrt_mul_lInftyDistConv_le_l2DistConv {n : ℕ} (x : BitString n) (Y Z : Finset (BitString n))
    (r : ℕ) (hZ : Z.Nonempty) (hZ_closed : ∀ z ∈ Z, ∀ B : Block n, #B ≤ r → flipBlock B z ∈ Y) :
    Real.sqrt r * lInftyDistConv x Y ≤ l2DistConv x Z := by
  have hY : Y.Nonempty := hZ.mono fun z hz => by simpa using hZ_closed z hz ∅ (Nat.zero_le _)
  have hsq := nat_mul_sq_lInftyDistConv_le_l2DistSqConv r x Y Z hZ hZ_closed
  have hp0 : 0 ≤ lInftyDistConv x Y := lInftyDistConv_nonneg x Y hY
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq hp0] at hsqrt
  exact hsqrt

/-! ## Claim 30: Bounded Random Variable Variance and Tail Bounds -/

/-- **Claim 30**: For `X : {0, 1}^n → [0, 1]` and `0 ≤ a`, if `Pr[X ≥ 𝔼[X] + a] ≤ b`, then
`Var[X] ≤ 2 * (a + b)`. -/
theorem cubeVar_le_of_prob_ge {n : ℕ} {X : BitString n → ℝ} (hX : IsBoundedCube X)
    {a b : ℝ} (ha : 0 ≤ a)
    (hprob : (#(Finset.univ.filter fun x => 𝔼 y, X y + a ≤ X x) : ℝ) / 2 ^ n ≤ b) :
    cubeVar X ≤ 2 * (a + b) := by
  set μ : ℝ := 𝔼 y : BitString n, X y
  let Y : BitString n → ℝ := fun x => X x - μ
  have hμ0 : 0 ≤ μ := expect_nonneg fun y _ => (hX y).1
  have hμ1 : μ ≤ 1 := expect_le Finset.univ_nonempty fun y _ => (hX y).2
  have hY_bd : ∀ x, |Y x| ≤ 1 := fun x => by
    have h1 := (hX x).1
    have h2 := (hX x).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hEY0 : 𝔼 x : BitString n, Y x = 0 := by
    simp only [Y, expect_sub_distrib, expect_const Finset.univ_nonempty]
    ring
  have hpos_neg : (𝔼 x : BitString n, max (Y x) 0) = 𝔼 x : BitString n, max (-Y x) 0 := by
    have hsub : ∀ x : BitString n, max (Y x) 0 - max (-Y x) 0 = Y x := fun x => by
      rcases le_or_gt 0 (Y x) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h.le, max_eq_left (by linarith)]; ring
    have he : (𝔼 x : BitString n, max (Y x) 0) - (𝔼 x : BitString n, max (-Y x) 0) = 0 := by
      rw [← expect_sub_distrib]
      simpa [hsub] using hEY0
    linarith
  let S := Finset.univ.filter fun x : BitString n => μ + a ≤ X x
  have hEY_pos : 𝔼 x : BitString n, max (Y x) 0 ≤ a + b := by
    have hpt : ∀ x : BitString n, max (Y x) 0 ≤ a + (if x ∈ S then (1 : ℝ) else 0) := by
      intro x
      by_cases hx : x ∈ S
      · have h1 := (abs_le.mp (hY_bd x)).2
        simp only [hx, ↓reduceIte]
        exact max_le (by linarith) (by linarith)
      · have hxlt : Y x < a := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
          dsimp only [Y]; linarith
        simp only [hx, ↓reduceIte, add_zero]
        exact max_le hxlt.le ha
    have hexp_le : 𝔼 x : BitString n, max (Y x) 0 ≤
        𝔼 x : BitString n, (a + if x ∈ S then (1 : ℝ) else 0) :=
      expect_le_expect fun x _ => hpt x
    have hcard_univ : (#(Finset.univ : Finset (BitString n)) : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have hexp_rhs : (𝔼 x : BitString n, (a + if x ∈ S then (1 : ℝ) else 0)) =
        a + (#S : ℝ) / 2 ^ n := by
      rw [expect_add_distrib, expect_const Finset.univ_nonempty,
        expect_eq_sum_div_card, Finset.sum_boole, hcard_univ]
      simp
    exact hexp_le.trans (hexp_rhs.trans_le (by linarith))
  have hvar_le : cubeVar X ≤ 𝔼 x : BitString n, |Y x| := by
    refine expect_le_expect fun x _ => ?_
    change (Y x) ^ 2 ≤ |Y x|
    have h1 := hY_bd x
    rw [← sq_abs (Y x)]
    nlinarith [abs_nonneg (Y x)]
  have habs_eq : (𝔼 x : BitString n, |Y x|) =
      (𝔼 x : BitString n, max (Y x) 0) + (𝔼 x : BitString n, max (-Y x) 0) := by
    rw [← expect_add_distrib]
    refine expect_congr rfl fun x _ => ?_
    rcases le_or_gt 0 (Y x) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
    · rw [abs_of_neg h, max_eq_right h.le, max_eq_left (by linarith), zero_add]
  linarith

/-- Two-sided tail lower bounds from **Claim 30**: if `0 ≤ a ≤ 2 * ε` and `9 * ε ≤ Var[f]`,
then both `{x | 𝔼 f + a ≤ f x}` and `{x | f x ≤ 𝔼 f - a}` have size at least `2 * ε * 2^n`. -/
theorem tail_card_ge_of_le_cubeVar {n : ℕ} {f : BitString n → ℝ} (hf : IsBoundedCube f)
    {ε a : ℝ} (hε : 0 < ε) (ha0 : 0 ≤ a) (ha2 : a ≤ 2 * ε) (hvar : 9 * ε ≤ cubeVar f) :
    2 * ε * (2 : ℝ) ^ n ≤ (#(Finset.univ.filter fun x => 𝔼 y, f y + a ≤ f x) : ℝ) ∧
    2 * ε * (2 : ℝ) ^ n ≤ (#(Finset.univ.filter fun x => f x ≤ 𝔼 y, f y - a) : ℝ) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  constructor
  · by_contra hlt
    push Not at hlt
    have hdiv : (#(Finset.univ.filter fun x => 𝔼 y, f y + a ≤ f x) : ℝ) / 2 ^ n < 2 * ε :=
      (div_lt_iff₀ hpow).mpr hlt
    have hc := cubeVar_le_of_prob_ge hf ha0 hdiv.le
    linarith
  · let g : BitString n → ℝ := fun x => 1 - f x
    have hg : IsBoundedCube g := fun x => ⟨sub_nonneg.mpr (hf x).2, by linarith [(hf x).1]⟩
    have hEg : 𝔼 y : BitString n, g y = 1 - 𝔼 y : BitString n, f y := by
      simp [g, expect_sub_distrib, expect_const Finset.univ_nonempty]
    have hvar_g : cubeVar g = cubeVar f := by
      refine expect_congr rfl fun x _ => ?_
      rw [hEg]
      dsimp only [g]
      ring
    have hfilt : (Finset.univ.filter fun x => 𝔼 y, g y + a ≤ g x) =
        Finset.univ.filter fun x => f x ≤ 𝔼 y, f y - a := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hEg, g]
      constructor <;> intro h <;> linarith
    by_contra hlt
    push Not at hlt
    have hdiv : (#(Finset.univ.filter fun x => 𝔼 y, g y + a ≤ g x) : ℝ) / 2 ^ n < 2 * ε := by
      rw [hfilt]
      exact (div_lt_iff₀ hpow).mpr hlt
    have hc := cubeVar_le_of_prob_ge hg ha0 hdiv.le
    linarith

/-! ## Theorem 27 (Theorem 3) and Corollary 4: Small Sensitive Blocks -/

theorem cubeVar_le_one {n : ℕ} {f : BitString n → ℝ} (hf : IsBoundedCube f) :
    cubeVar f ≤ 1 := by
  have h0 : 0 ≤ 𝔼 y : BitString n, f y := expect_nonneg fun y _ => (hf y).1
  have h1 : 𝔼 y : BitString n, f y ≤ 1 := expect_le Finset.univ_nonempty fun y _ => (hf y).2
  refine expect_le Finset.univ_nonempty fun x _ => ?_
  have hx1 := (hf x).1
  have hx2 := (hf x).2
  have hdiff : |f x - 𝔼 y : BitString n, f y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← sq_abs]
  nlinarith [abs_nonneg (f x - 𝔼 y : BitString n, f y)]

/-- **Theorem 27 / Theorem 3**: For `f : {0, 1}^n → [0, 1]` with `Var[f] ≥ 9 * ε` (`ε > 0`),
taking `r = ⌈4 * max(FC_ε(f), 1)^2 * log(2 / ε^2)⌉`, at least `ε * 2^n` inputs are
`(r, ε)`-sensitive. -/
theorem theorem27_smallSensitive_density {n : ℕ} {f : BitString n → ℝ} (hf : IsBoundedCube f)
    {ε : ℝ} (hε : 0 < ε) (hvar : 9 * ε ≤ cubeVar f) :
    let k := max (fcEps f ε) 1
    let r := Nat.ceil (4 * k ^ 2 * Real.log (2 / ε ^ 2))
    ε * (2 : ℝ) ^ n ≤
      (#(@Finset.filter _ (IsSmallSensitive f r ε) (Classical.decPred _) Finset.univ) : ℝ) := by
  classical
  dsimp only
  set k : ℝ := max (fcEps f ε) 1
  set r : ℕ := Nat.ceil (4 * k ^ 2 * Real.log (2 / ε ^ 2))
  have hk1 : 1 ≤ k := le_max_right _ _
  have hkpos : 0 < k := by positivity
  set μ : ℝ := 𝔼 y : BitString n, f y
  let X : Finset (BitString n) := Finset.univ.filter fun x => f x ≤ μ - 0
  let Y : Finset (BitString n) := Finset.univ.filter fun y => μ + ε ≤ f y
  let Z : Finset (BitString n) := Finset.univ.filter fun z => μ + 2 * ε ≤ f z
  let W : Finset (BitString n) := Z.filter (IsSmallInsensitive f r ε)
  have hX_card : 2 * ε * (2 : ℝ) ^ n ≤ (#X : ℝ) :=
    (tail_card_ge_of_le_cubeVar hf hε le_rfl (by linarith) hvar).2
  have hY_card : 2 * ε * (2 : ℝ) ^ n ≤ (#Y : ℝ) :=
    (tail_card_ge_of_le_cubeVar hf hε hε.le (by linarith) hvar).1
  have hZ_card : 2 * ε * (2 : ℝ) ^ n ≤ (#Z : ℝ) :=
    (tail_card_ge_of_le_cubeVar hf hε (by linarith) le_rfl hvar).1
  have hX_ne : X.Nonempty := Finset.card_pos.mp (by
    have h : (0 : ℝ) < (#X : ℝ) := lt_of_lt_of_le (by positivity) hX_card
    exact_mod_cast h)
  have hY_ne : Y.Nonempty := Finset.card_pos.mp (by
    have h : (0 : ℝ) < (#Y : ℝ) := lt_of_lt_of_le (by positivity) hY_card
    exact_mod_cast h)
  have hW_lt : (#W : ℝ) < ε * (2 : ℝ) ^ n := by
    by_contra hW_ge
    push Not at hW_ge
    have hW_ne : W.Nonempty := Finset.card_pos.mp (by
      have h : (0 : ℝ) < (#W : ℝ) := lt_of_lt_of_le (by positivity) hW_ge
      exact_mod_cast h)
    have hY_diff : ∀ x ∈ X, ∀ y ∈ Y, ε ≤ |f x - f y| := by
      intro x hx y hy
      have hx' : f x ≤ μ := by simpa [X] using (Finset.mem_filter.mp hx).2
      have hy' : μ + ε ≤ f y := (Finset.mem_filter.mp hy).2
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    have hW_closed : ∀ w ∈ W, ∀ B : Block n, #B ≤ r → flipBlock B w ∈ Y := by
      intro w hw B hB
      rcases Finset.mem_filter.mp hw with ⟨hwZ, hwIns⟩
      have hwZ' : μ + 2 * ε ≤ f w := (Finset.mem_filter.mp hwZ).2
      have hlt : |f w - f (flipBlock B w)| < ε := by
        by_contra hge
        push Not at hge
        exact hwIns ⟨B, by exact_mod_cast hB, hge⟩
      have hsub := (abs_lt.mp hlt).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    have hdist_W : ∀ x ∈ X, Real.sqrt r / k ≤ l2DistConv x W := by
      intro x hx
      have h28 : k⁻¹ ≤ lInftyDistConv x Y := by
        have hfc_le : fcEpsAt f ε x ≤ k := (fcEpsAt_le_fcEps f ε x).trans (le_max_left _ _)
        have hfc_pos : 0 < fcEpsAt f ε x := by
          rcases hY_ne with ⟨y₀, hy₀⟩
          have hB₀ : diffBlock x y₀ ∈ sensBlocksEps f ε x := by
            rw [mem_sensBlocksEps, flipBlock_diffBlock, abs_sub_comm]
            exact hY_diff x hx y₀ hy₀
          have hS : (sensBlocksEps f ε x).Nonempty := ⟨diffBlock x y₀, hB₀⟩
          have hn : 0 < n := pos_of_mem_sensBlocksEps_nonempty hε hS
          obtain ⟨v, _, _, _, _, _, _, _, hsmooth, hpC⟩ := exists_optimal_smooth_cover hn hS
          have hvpos : 0 < v := by
            have h := inv_card_le_pSmooth hn hS (empty_notMem_sensBlocksEps hε x)
            rw [hsmooth] at h
            exact lt_of_lt_of_le (by positivity) h
          rw [fcEpsAt_eq_of_nonempty hS, hpC]
          exact inv_pos.mpr hvpos
        have hkinv : k⁻¹ ≤ (fcEpsAt f ε x)⁻¹ := inv_anti₀ hfc_pos hfc_le
        exact hkinv.trans (inv_fcEpsAt_le_lInftyDistConv f hε x hY_ne (hY_diff x hx))
      have h29 := sqrt_mul_lInftyDistConv_le_l2DistConv x Y W r hW_ne hW_closed
      calc
        Real.sqrt r / k = Real.sqrt r * k⁻¹ := div_eq_mul_inv _ _
        _ ≤ Real.sqrt r * lInftyDistConv x Y :=
          mul_le_mul_of_nonneg_left h28 (Real.sqrt_nonneg _)
        _ ≤ l2DistConv x W := h29
    have htal := talagrand_cube X W (lam := Real.sqrt r / k) (by positivity) hdist_W
    have hr_ge : 4 * k ^ 2 * Real.log (2 / ε ^ 2) ≤ (r : ℝ) := Nat.le_ceil _
    have hexp_le : Real.exp (-(Real.sqrt r / k) ^ 2 / 4) ≤ ε ^ 2 / 2 := by
      have hsq : -(Real.sqrt r / k) ^ 2 / 4 = -((r : ℝ) / (4 * k ^ 2)) := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
        ring
      rw [hsq]
      have hle_neg : -((r : ℝ) / (4 * k ^ 2)) ≤ -Real.log (2 / ε ^ 2) := by
        have hk4 : 0 < 4 * k ^ 2 := by positivity
        have hdiv : Real.log (2 / ε ^ 2) ≤ (r : ℝ) / (4 * k ^ 2) := by
          rw [le_div_iff₀ hk4]
          linarith
        linarith
      calc
        Real.exp (-((r : ℝ) / (4 * k ^ 2))) ≤ Real.exp (-Real.log (2 / ε ^ 2)) :=
          Real.exp_le_exp.mpr hle_neg
        _ = (Real.exp (Real.log (2 / ε ^ 2)))⁻¹ := Real.exp_neg _
        _ = (2 / ε ^ 2)⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = ε ^ 2 / 2 := by field_simp
    have hbig : 2 * ε ^ 2 ≤ (#X : ℝ) * (#W : ℝ) / (2 : ℝ) ^ (2 * n) := by
      have hpow_eq : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
        rw [two_mul, pow_add]
      rw [hpow_eq]
      calc
        2 * ε ^ 2 = (2 * ε * (2 : ℝ) ^ n) * (ε * (2 : ℝ) ^ n) / ((2 : ℝ) ^ n * (2 : ℝ) ^ n) := by
          field_simp
        _ ≤ (#X : ℝ) * (#W : ℝ) / ((2 : ℝ) ^ n * (2 : ℝ) ^ n) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul hX_card hW_ge (by positivity) (by positivity)
    have hfinal : 2 * ε ^ 2 ≤ ε ^ 2 / 2 := hbig.trans (htal.trans hexp_le)
    linarith [sq_pos_of_pos hε]
  have hsub_ZW : Z \ W ⊆
      @Finset.filter _ (IsSmallSensitive f r ε) (Classical.decPred _) Finset.univ := by
    intro z hz
    rw [Finset.mem_sdiff] at hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hno
    exact hz.2 (Finset.mem_filter.mpr ⟨hz.1, hno⟩)
  have hW_sub_Z : W ⊆ Z := Finset.filter_subset _ Z
  have hcard_diff : ((#Z : ℝ) - (#W : ℝ)) ≤ (#(Z \ W) : ℝ) := by
    have hnat : #Z - #W = #(Z \ W) := (Finset.card_sdiff_of_subset hW_sub_Z).symm
    have hle : #W ≤ #Z := Finset.card_le_card hW_sub_Z
    have hcast : ((#Z - #W : ℕ) : ℝ) = (#Z : ℝ) - (#W : ℝ) := Nat.cast_sub hle
    rw [← hnat, hcast]
  have hcard_sens :
      (#(Z \ W) : ℝ) ≤
        (#(@Finset.filter _ (IsSmallSensitive f r ε) (Classical.decPred _) Finset.univ) : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_ZW
  linarith

/-- Alias for **Theorem 3** (`theorem27_smallSensitive_density`). -/
theorem theorem3_smallSensitive_density {n : ℕ} {f : BitString n → ℝ} (hf : IsBoundedCube f)
    {ε : ℝ} (hε : 0 < ε) (hvar : 9 * ε ≤ cubeVar f) :
    let k := max (fcEps f ε) 1
    let r := Nat.ceil (4 * k ^ 2 * Real.log (2 / ε ^ 2))
    ε * (2 : ℝ) ^ n ≤
      (#(@Finset.filter _ (IsSmallSensitive f r ε) (Classical.decPred _) Finset.univ) : ℝ) :=
  theorem27_smallSensitive_density hf hε hvar

/-- **Corollary 4**: For `2 ≤ n`, any bounded degree-`d` polynomial `f : {0, 1}^n → [0, 1]`
with `Var[f] ≥ 9 * ε` (`ε > 0`) has at least `ε * 2^n` points that are `(r, ε)`-sensitive for an
explicit `r ≤ 4 * (84934656 * max(d, 1)^8 * (log_2 n)^{16} / ε^4)^2 * log(2 / ε^2) + 1`. -/
theorem corollary4_smallSensitive_deg {n d : ℕ} (hn2 : 2 ≤ n) {f : BitString n → ℝ}
    (hf : IsBoundedCube f) (hdeg : HasDegreeLe f d) {ε : ℝ} (hε : 0 < ε)
    (hvar : 9 * ε ≤ cubeVar f) :
    ∃ r : ℕ,
      (r : ℝ) ≤
        4 * (84934656 * (max (d : ℝ) 1) ^ 8 * (Real.logb 2 n) ^ 16 / ε ^ 4) ^ 2 *
          Real.log (2 / ε ^ 2) + 1 ∧
      ε * (2 : ℝ) ^ n ≤
        (#(@Finset.filter _ (IsSmallSensitive f r ε) (Classical.decPred _) Finset.univ) : ℝ) := by
  let k := max (fcEps f ε) 1
  let r := Nat.ceil (4 * k ^ 2 * Real.log (2 / ε ^ 2))
  refine ⟨r, ?_, theorem27_smallSensitive_density hf hε hvar⟩
  have h13 := fcEps_le_of_degree hn2 hf hdeg hε
  have hε1 : ε ≤ 1 / 9 := by linarith [cubeVar_le_one hf]
  have hlog1 : 1 ≤ Real.logb 2 n :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr
      (by exact_mod_cast (by omega : 2 ≤ n))
  have hd1 : (1 : ℝ) ≤ max (d : ℝ) 1 := le_max_right _ _
  have hbig1 : (1 : ℝ) ≤ 84934656 * (max (d : ℝ) 1) ^ 8 * (Real.logb 2 n) ^ 16 / ε ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    have hpowd : 1 ≤ (max (d : ℝ) 1) ^ 8 := one_le_pow₀ hd1
    have hpowl : 1 ≤ (Real.logb 2 n) ^ 16 := one_le_pow₀ hlog1
    have hpowe : ε ^ 4 ≤ 1 := pow_le_one₀ hε.le (by linarith)
    nlinarith
  have hk_le : k ≤ 84934656 * (max (d : ℝ) 1) ^ 8 * (Real.logb 2 n) ^ 16 / ε ^ 4 :=
    max_le h13 hbig1
  have hk_sq : k ^ 2 ≤ (84934656 * (max (d : ℝ) 1) ^ 8 * (Real.logb 2 n) ^ 16 / ε ^ 4) ^ 2 :=
    pow_le_pow_left₀ (le_trans zero_le_one (le_max_right _ _)) hk_le 2
  have hlog_pos : 0 ≤ Real.log (2 / ε ^ 2) := by
    refine Real.log_nonneg ?_
    rw [one_le_div (by positivity)]
    nlinarith
  have hmul : 4 * k ^ 2 * Real.log (2 / ε ^ 2) ≤
      4 * (84934656 * (max (d : ℝ) 1) ^ 8 * (Real.logb 2 n) ^ 16 / ε ^ 4) ^ 2 *
        Real.log (2 / ε ^ 2) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_sq (by norm_num)) hlog_pos
  have hceil := Nat.ceil_lt_add_one (a := 4 * k ^ 2 * Real.log (2 / ε ^ 2))
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg k)) hlog_pos)
  linarith

end Papers.lipics_itcs_2023_84
