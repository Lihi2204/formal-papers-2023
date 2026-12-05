module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr A. Borodin, Eva Kopecká, "Convergence
   of remote projections onto convex sets", arXiv:2312.17574, https://arxiv.org/abs/2312.17574.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17574.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Non-Uniform Quasi-Symmetry Counterexample (Example 2)

This module formalizes Example 2 (`\label{nunifsym}`, `main.tex:447-491`) of Borodin and Kopecká
(*Convergence of remote projections onto convex sets*, `arXiv:2312.17574`):

* `example_nunifsym`: countable family of closed, convex, quasi-symmetric sets in any
  infinite-dimensional real Hilbert space with attained maximum distance whose remotest projection
  sequence fails to converge in norm.
-/

public section
noncomputable section

namespace Papers.arxiv_2312_17574

open Filter Set
open scoped InnerProductSpace Topology

private lemma isClosed_image_sub_ex {X : Type*} [NormedAddCommGroup X] {C : Set X}
    (hcl : IsClosed C) (a : X) : IsClosed ((fun x ↦ x - a) '' C) := by
  have heq : (fun x ↦ x - a) '' C = (fun y ↦ y + a) ⁻¹' C := by
    ext y; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, h⟩ ↦ by simpa [← h] using hx, fun hy ↦ ⟨y + a, hy, by abel⟩⟩
  rw [heq]; exact hcl.preimage (continuous_id.add continuous_const)

private lemma convex_image_sub_ex {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X}
    (hconv : Convex ℝ C) (a : X) : Convex ℝ ((fun x ↦ x - a) '' C) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
  refine ⟨s • x + t • y, hconv hx hy hs ht hst, ?_⟩
  dsimp only; have h1 : s • a + t • a = a := by rw [← add_smul, hst, one_smul]
  rw [smul_sub, smul_sub]
  calc s • x + t • y - a = s • x + t • y - (s • a + t • a) := by rw [h1]
    _ = s • x - s • a + (t • y - t • a) := by abel

private lemma exists_unit_orthogonal_fin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hinf : ¬ FiniteDimensional ℝ H)
    (n : ℕ) (v : Fin n → H) : ∃ w : H, ‖w‖ = 1 ∧ ∀ i : Fin n, ⟪v i, w⟫_ℝ = 0 := by
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range v)
  have hfin : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  have : S.HasOrthogonalProjection :=
    (Submodule.hasOrthogonalProjection_iff_isClosed).mpr S.isClosed_of_finiteDimensional
  have hne_top : S ≠ ⊤ := fun htop ↦ hinf <| by
    have : Module.Finite ℝ (⊤ : Submodule ℝ H) := htop ▸ hfin
    exact Module.Finite.equiv Submodule.topEquiv
  have hbot : Sᗮ ≠ ⊥ := fun hbot ↦ hne_top <| by
    have := Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := S)
    rwa [hbot, sup_bot_eq] at this
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  refine ⟨‖z‖⁻¹ • z, by simp [norm_smul, norm_ne_zero_iff.mpr hz0], fun i ↦ ?_⟩
  rw [inner_smul_right, (Submodule.mem_orthogonal S z).mp hz (v i) (Submodule.subset_span ⟨i, rfl⟩),
    mul_zero]

private lemma exists_orthonormal_nat {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hinf : ¬ FiniteDimensional ℝ H) :
    ∃ u : ℕ → H, Orthonormal ℝ u := by
  choose next hnext_norm hnext_orth using exists_unit_orthogonal_fin hinf
  let u : ℕ → H := WellFounded.fix Nat.lt_wfRel.wf fun n f ↦ next n (fun i : Fin n ↦ f i.val i.isLt)
  have hu_eq : ∀ n, u n = next n (fun i : Fin n ↦ u i.val) := fun n ↦
    WellFounded.fix_eq Nat.lt_wfRel.wf (fun n f ↦ next n (fun i : Fin n ↦ f i.val i.isLt)) n
  refine ⟨u, orthonormal_iff_ite.mpr fun m n ↦ ?_⟩
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte, real_inner_self_eq_norm_sq, hu_eq m, hnext_norm, one_pow]
  · simp only [hmn, ↓reduceIte]
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · rw [hu_eq n]; exact hnext_orth n (fun i : Fin n ↦ u i.val) ⟨m, hlt⟩
    · rw [real_inner_comm, hu_eq m]; exact hnext_orth m (fun i : Fin m ↦ u i.val) ⟨n, hgt⟩

private def exN (k : ℕ) : ℕ := 2 ^ (k + 7)
private def exBlockStart : ℕ → ℕ | 0 => 0 | k + 1 => exBlockStart k + exN k
private lemma exN_ge (k : ℕ) : 128 ≤ exN k :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 7 k))
private lemma exN_pos (k : ℕ) : 0 < exN k := lt_of_lt_of_le (by omega) (exN_ge k)
private lemma exBlockStart_strictMono : StrictMono exBlockStart :=
  strictMono_nat_of_lt_succ fun k ↦ Nat.lt_add_of_pos_right (exN_pos k)
private lemma exists_lt_exBlockStart (m : ℕ) : ∃ k, m < exBlockStart (k + 1) :=
  ⟨m, lt_of_lt_of_le (Nat.lt_succ_self m) (exBlockStart_strictMono.id_le (m + 1))⟩
private def exK (m : ℕ) : ℕ := Nat.find (exists_lt_exBlockStart m)
private def exJ (m : ℕ) : ℕ := m - exBlockStart (exK m)

private lemma exBlockStart_exK_le (m : ℕ) : exBlockStart (exK m) ≤ m := by
  cases hk : exK m with
  | zero => simp [exBlockStart]
  | succ k' =>
    have hlt : k' < Nat.find (exists_lt_exBlockStart m) := by dsimp only [exK] at hk; omega
    have := Nat.find_min (exists_lt_exBlockStart m) hlt; omega

private lemma exJ_lt (m : ℕ) : exJ m < exN (exK m) := by
  have h1 := exBlockStart_exK_le m
  have h2 : m < exBlockStart (exK m) + exN (exK m) := Nat.find_spec (exists_lt_exBlockStart m)
  dsimp only [exJ]; omega

private lemma exBlockStart_add_exJ (m : ℕ) : exBlockStart (exK m) + exJ m = m := by
  have := exBlockStart_exK_le m; dsimp only [exJ]; omega

private lemma exK_eq_of_mem {m k : ℕ} (hlo : exBlockStart k ≤ m)
    (hhi : m < exBlockStart (k + 1)) : exK m = k := by
  have hle : exK m ≤ k := Nat.find_min' (exists_lt_exBlockStart m) hhi
  by_contra hne
  have h1 : exBlockStart (exK m + 1) ≤ exBlockStart k :=
    exBlockStart_strictMono.monotone (Nat.succ_le_of_lt (lt_of_le_of_ne hle hne))
  have h2 : m < exBlockStart (exK m + 1) := Nat.find_spec (exists_lt_exBlockStart m)
  omega

private lemma exK_block_add {k j : ℕ} (hj : j < exN k) : exK (exBlockStart k + j) = k :=
  exK_eq_of_mem (Nat.le_add_right _ _) (by simp only [exBlockStart]; omega)

private lemma exJ_block_add {k j : ℕ} (hj : j < exN k) : exJ (exBlockStart k + j) = j := by
  dsimp only [exJ]; rw [exK_block_add hj]; omega

private def exA : ℕ → ℝ | 0 => (exN 0 : ℝ) | l + 1 => (1 + exA l) * (exN (l + 1) : ℝ)

private lemma one_le_exA (l : ℕ) : 1 ≤ exA l := by
  induction l with
  | zero =>
    have h : (128 : ℝ) ≤ exN 0 := by exact_mod_cast exN_ge 0
    dsimp only [exA]; linarith
  | succ l ih =>
    have h : (128 : ℝ) ≤ exN (l + 1) := by exact_mod_cast exN_ge (l + 1)
    dsimp only [exA]; nlinarith only [h, ih]

private lemma exA_mono : Monotone exA := monotone_nat_of_le_succ fun l ↦ by
  have h : (128 : ℝ) ≤ exN (l + 1) := by exact_mod_cast exN_ge (l + 1)
  dsimp only [exA]; nlinarith only [h, one_le_exA l]

private def exRho : ℕ → ℝ | 0 => 1 / 4 | m + 1 => exRho m / (4 * exA m)

private lemma exRho_pos (m : ℕ) : 0 < exRho m := by
  induction m with
  | zero => dsimp only [exRho]; norm_num
  | succ m ih => dsimp only [exRho]; positivity [lt_of_lt_of_le zero_lt_one (one_le_exA m)]

private lemma exRho_succ_le (m : ℕ) : exRho (m + 1) ≤ exRho m / 4 :=
  div_le_div_of_nonneg_left (exRho_pos m).le (by norm_num) (by linarith [one_le_exA m])

private lemma exRho_le_pow (m : ℕ) : exRho m ≤ (1 / 4 : ℝ) ^ (m + 1) := by
  induction m with
  | zero => dsimp only [exRho]; norm_num
  | succ m ih =>
    calc exRho (m + 1) ≤ exRho m / 4 := exRho_succ_le m
      _ ≤ (1 / 4 : ℝ) ^ (m + 1) / 4 := div_le_div_of_nonneg_right ih (by norm_num)
      _ = (1 / 4 : ℝ) ^ (m + 2) := by rw [pow_succ]; ring

private lemma exRho_le_quarter (m : ℕ) : exRho m ≤ 1 / 4 :=
  (exRho_le_pow m).trans <| by
    rw [pow_succ]
    nlinarith only [pow_le_one₀ (n := m) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) ≤ 1)]

private lemma exRho_antitone : Antitone exRho :=
  antitone_nat_of_succ_le fun m ↦ by linarith [exRho_succ_le m, exRho_pos m]

private lemma exRho_tendsto_zero : Tendsto exRho atTop (𝓝 0) :=
  squeeze_zero (fun m ↦ (exRho_pos m).le) exRho_le_pow <|
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)

private lemma sqrt_one_add_exRho_sq_bounds (m : ℕ) :
    1 ≤ Real.sqrt (1 + exRho m ^ 2) ∧ Real.sqrt (1 + exRho m ^ 2) ≤ Real.sqrt (17 / 16) ∧
    Real.sqrt (1 + exRho m ^ 2) ≤ 2 :=
  ⟨Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg (exRho m)])),
   Real.sqrt_le_sqrt (by nlinarith only [exRho_le_quarter m, exRho_pos m]),
   (Real.sqrt_le_sqrt (by nlinarith only [exRho_le_quarter m, exRho_pos m] :
      1 + exRho m ^ 2 ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))⟩

private lemma exRho_block_ratio (k : ℕ) :
    2 * (exRho (exBlockStart (k + 1)) / exRho (exBlockStart (k + 1) - 1)) * exA k ≤ 1 := by
  set q : ℕ := exBlockStart (k + 1) - 1
  have h1 : k + 1 ≤ exBlockStart (k + 1) := exBlockStart_strictMono.id_le (k + 1)
  have hq_succ : q + 1 = exBlockStart (k + 1) := Nat.sub_add_cancel (by omega)
  have hAk_le : exA k ≤ exA q := exA_mono (by dsimp only [q]; omega)
  rw [← hq_succ, show exRho (q + 1) = exRho q / (4 * exA q) from rfl]
  have hAq_pos : 0 < exA q := lt_of_lt_of_le zero_lt_one (one_le_exA q)
  rw [show 2 * (exRho q / (4 * exA q) / exRho q) * exA k = exA k / (2 * exA q) by
    field_simp [(exRho_pos q).ne', hAq_pos.ne']; ring, div_le_one (by positivity)]
  linarith

private def exDelta (k : ℕ) : ℝ := Real.pi / (2 * (exN k : ℝ))
private def exPsi (k j : ℕ) : ℝ := ((j + 1 : ℕ) : ℝ) * exDelta k

private lemma exDelta_bounds (k : ℕ) : 0 < exDelta k ∧ exDelta k ≤ Real.pi / 256 := by
  have hpos : (0 : ℝ) < exN k := by exact_mod_cast exN_pos k
  have hge : (128 : ℝ) ≤ exN k := by exact_mod_cast exN_ge k
  exact ⟨by dsimp only [exDelta]; positivity [Real.pi_pos],
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)⟩

private lemma exPsi_bounds {k j : ℕ} (hj : j < exN k) :
    exDelta k ≤ exPsi k j ∧ exPsi k j ≤ Real.pi / 2 := by
  have h1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  have h2 : ((j + 1 : ℕ) : ℝ) ≤ exN k := by exact_mod_cast Nat.succ_le_of_lt hj
  have hpos : (0 : ℝ) < exN k := by exact_mod_cast exN_pos k
  refine ⟨by dsimp only [exPsi]; nlinarith only [h1, (exDelta_bounds k).1], ?_⟩
  dsimp only [exPsi, exDelta]
  calc ((j + 1 : ℕ) : ℝ) * (Real.pi / (2 * (exN k : ℝ)))
      ≤ (exN k : ℝ) * (Real.pi / (2 * (exN k : ℝ))) :=
        mul_le_mul_of_nonneg_right h2 (by positivity [Real.pi_pos])
    _ = Real.pi / 2 := by field_simp [hpos.ne']

private lemma exPsi_last (k : ℕ) : exPsi k (exN k - 1) = Real.pi / 2 := by
  have hposR : (0 : ℝ) < exN k := by exact_mod_cast exN_pos k
  dsimp only [exPsi, exDelta]; rw [Nat.sub_add_cancel (exN_pos k)]; field_simp [hposR.ne']

private lemma inv_exN_le_sin_exDelta (k : ℕ) : (1 : ℝ) / (exN k : ℝ) ≤ Real.sin (exDelta k) := by
  have h := Real.mul_le_sin (exDelta_bounds k).1.le
    (by linarith [(exDelta_bounds k).2, Real.pi_pos])
  have hposR : (0 : ℝ) < exN k := by exact_mod_cast exN_pos k
  rwa [show 2 / Real.pi * exDelta k = 1 / (exN k : ℝ) by
    dsimp only [exDelta]; field_simp [Real.pi_pos.ne', hposR.ne']] at h

private lemma sum_exDelta_le (K : ℕ) : ∑ k ∈ Finset.range K, exDelta k ≤ Real.pi / 128 := by
  have hterm : ∀ k : ℕ, exDelta k = (Real.pi / 256) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    dsimp only [exDelta, exN]; rw [one_div, inv_pow]; push_cast [pow_add]; field_simp; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hgeom : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
    linarith [show ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K by ring]
  nlinarith only [hgeom, Real.pi_pos]

private def exCoord : ℕ → ℝ | 0 => -1 | k + 1 => exCoord k * Real.tan (exDelta k / 2)

private lemma tan_exDelta_div_two_bounds (k : ℕ) :
    0 < Real.tan (exDelta k / 2) ∧ Real.tan (exDelta k / 2) ≤ 1 / 2 := by
  have hx_pos : 0 < exDelta k / 2 := by linarith [(exDelta_bounds k).1]
  have hsin_pos : 0 < Real.sin (exDelta k / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [(exDelta_bounds k).2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos (exDelta k / 2) :=
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [(exDelta_bounds k).2, Real.pi_pos]⟩
  have hsin_le : Real.sin (exDelta k / 2) ≤ 1 / 4 := by
    linarith [Real.sin_le hx_pos.le, (exDelta_bounds k).2, Real.pi_lt_four]
  have hcos_ge : 1 / 2 ≤ Real.cos (exDelta k / 2) := by
    nlinarith only [Real.sin_sq_add_cos_sq (exDelta k / 2), hsin_pos, hsin_le, hcos_pos]
  rw [Real.tan_eq_sin_div_cos]
  exact ⟨div_pos hsin_pos hcos_pos, (div_le_iff₀ hcos_pos).mpr (by linarith)⟩

private lemma exCoord_neg (k : ℕ) : exCoord k < 0 := by
  induction k with
  | zero => dsimp only [exCoord]; norm_num
  | succ k ih => exact mul_neg_of_neg_of_pos ih (tan_exDelta_div_two_bounds k).1

private lemma abs_exCoord_le (k : ℕ) : |exCoord k| ≤ (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => dsimp only [exCoord]; norm_num
  | succ k ih =>
    dsimp only [exCoord]; rw [abs_mul, abs_of_pos (tan_exDelta_div_two_bounds k).1, pow_succ]
    exact mul_le_mul ih (tan_exDelta_div_two_bounds k).2
      (tan_exDelta_div_two_bounds k).1.le (by positivity)

private lemma convexProjection_orthHyperplane {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {e₀ : H} (he₀ : ‖e₀‖ = 1) (y : H) :
    let D : Set H := {z : H | ⟪e₀, z⟫_ℝ = 0}
    convexProjection D y = y - ⟪e₀, y⟫_ℝ • e₀ ∧ Metric.infDist y D = |⟪e₀, y⟫_ℝ| := by
  intro D
  have hD_cl : IsClosed D := isClosed_singleton.preimage (innerSL ℝ e₀).continuous
  have hD_conv : Convex ℝ D := fun u hu v hv s t _ _ _ ↦ by
    change ⟪e₀, s • u + t • v⟫_ℝ = 0
    rw [inner_add_right, inner_smul_right, inner_smul_right, hu, hv]; ring
  have hD_ne : D.Nonempty := ⟨0, by simp [D]⟩
  have hp : convexProjection D y = y - ⟪e₀, y⟫_ℝ • e₀ := by
    rw [convexProjection_eq_iff_inner_le_zero hD_ne hD_cl hD_conv]
    refine ⟨?_, fun w hw ↦ ?_⟩
    · change ⟪e₀, y - ⟪e₀, y⟫_ℝ • e₀⟫_ℝ = 0
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₀]; ring
    · rw [show y - (y - ⟪e₀, y⟫_ℝ • e₀) = ⟪e₀, y⟫_ℝ • e₀ by abel, real_inner_smul_left,
        inner_sub_right, inner_sub_right, hw, inner_smul_right, real_inner_self_eq_norm_sq, he₀]
      simp
  refine ⟨hp, ?_⟩
  rw [infDist_eq_norm_sub_convexProjection hD_ne hD_cl hD_conv, hp,
    show y - (y - ⟪e₀, y⟫_ℝ • e₀) = ⟪e₀, y⟫_ℝ • e₀ by abel, norm_smul, Real.norm_eq_abs, he₀,
    mul_one]

private lemma convexProjection_halfspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H} (hg : g ≠ 0) (y : H) :
    let K : Set H := {z : H | ⟪g, z⟫_ℝ ≤ 0}
    convexProjection K y = y - (max 0 ⟪g, y⟫_ℝ / ‖g‖ ^ 2) • g ∧
    Metric.infDist y K = max 0 ⟪g, y⟫_ℝ / ‖g‖ := by
  intro K
  have hK_cl : IsClosed K := isClosed_Iic.preimage (innerSL ℝ g).continuous
  have hK_conv : Convex ℝ K := fun u hu v hv s t hs ht _ ↦ by
    change ⟪g, s • u + t • v⟫_ℝ ≤ 0
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    nlinarith only [hs, ht, show ⟪g, u⟫_ℝ ≤ 0 from hu, show ⟪g, v⟫_ℝ ≤ 0 from hv]
  have hK_ne : K.Nonempty := ⟨0, by simp [K]⟩
  have hgn_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hp : convexProjection K y = y - (max 0 ⟪g, y⟫_ℝ / ‖g‖ ^ 2) • g := by
    rw [convexProjection_eq_iff_inner_le_zero hK_ne hK_cl hK_conv]
    by_cases hle : ⟪g, y⟫_ℝ ≤ 0
    · rw [max_eq_left hle, zero_div, zero_smul, sub_zero]; exact ⟨hle, fun _ _ ↦ by simp⟩
    · have hpos : 0 < ⟪g, y⟫_ℝ := lt_of_not_ge hle
      rw [max_eq_right hpos.le]
      have hpg : ⟪g, y - (⟪g, y⟫_ℝ / ‖g‖ ^ 2) • g⟫_ℝ = 0 := by
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ (by positivity)]; ring
      refine ⟨hpg.le, fun w hw ↦ ?_⟩
      rw [show y - (y - (⟪g, y⟫_ℝ / ‖g‖ ^ 2) • g) = (⟪g, y⟫_ℝ / ‖g‖ ^ 2) • g by abel,
        real_inner_smul_left, inner_sub_right, hpg, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hpos.le (sq_nonneg _)) hw
  refine ⟨hp, ?_⟩
  rw [infDist_eq_norm_sub_convexProjection hK_ne hK_cl hK_conv, hp,
    show y - (y - (max 0 ⟪g, y⟫_ℝ / ‖g‖ ^ 2) • g) = (max 0 ⟪g, y⟫_ℝ / ‖g‖ ^ 2) • g by abel,
    norm_smul, Real.norm_of_nonneg (div_nonneg (le_max_left _ _) (sq_nonneg _))]
  field_simp [hgn_pos.ne']

private def exWvec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : ℕ → H) (k j : ℕ) : H :=
  Real.sin (exPsi k j) • u (k + 1) - Real.cos (exPsi k j) • u (k + 2)

private def exUvec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : ℕ → H) (k j : ℕ) : H :=
  Real.cos (exPsi k j) • u (k + 1) + Real.sin (exPsi k j) • u (k + 2)

private def exG {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : ℕ → H) (m : ℕ) : H := u 0 + exRho m • exWvec u (exK m) (exJ m)

private def exFam {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : ℕ → H) : ℕ → Set H
  | 0 => {y : H | ⟪u 0, y⟫_ℝ = 0}
  | m + 1 => {y : H | ⟪exG u m, y⟫_ℝ ≤ 0}

private lemma exWvec_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℕ → H} (hu : Orthonormal ℝ u) (k j : ℕ) : ‖exWvec u k j‖ = 1 := by
  have hsq : ‖exWvec u k j‖ ^ 2 = 1 := by
    dsimp only [exWvec]
    rw [norm_sub_sq_real, norm_smul, norm_smul, hu.1 (k + 1), hu.1 (k + 2), mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, inner_smul_right,
      hu.2 (by omega)]
    linarith [Real.sin_sq_add_cos_sq (exPsi k j)]
  nlinarith only [hsq, norm_nonneg (exWvec u k j)]

private lemma exUvec_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℕ → H} (hu : Orthonormal ℝ u) (k j : ℕ) : ‖exUvec u k j‖ = 1 := by
  have hsq : ‖exUvec u k j‖ ^ 2 = 1 := by
    dsimp only [exUvec]
    rw [norm_add_sq_real, norm_smul, norm_smul, hu.1 (k + 1), hu.1 (k + 2), mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, inner_smul_right,
      hu.2 (by omega)]
    linarith [Real.sin_sq_add_cos_sq (exPsi k j)]
  nlinarith only [hsq, norm_nonneg (exUvec u k j)]

private lemma exWvec_orth_u0 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℕ → H} (hu : Orthonormal ℝ u) (k j : ℕ) : ⟪u 0, exWvec u k j⟫_ℝ = 0 := by
  dsimp only [exWvec]
  rw [inner_sub_right, inner_smul_right, inner_smul_right, hu.2 (by omega), hu.2 (by omega)]; ring

private lemma exWvec_inner_u {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℕ → H} (hu : Orthonormal ℝ u) (k j l : ℕ) :
    ⟪u (l + 1), exWvec u k j⟫_ℝ =
      (if k = l then Real.sin (exPsi k j) else 0) -
      (if k + 1 = l then Real.cos (exPsi k j) else 0) := by
  dsimp only [exWvec]; rw [inner_sub_right, inner_smul_right, inner_smul_right]
  by_cases h1 : k = l
  · subst h1; have h2 : k + 1 ≠ k := by omega
    simp only [h2, ↓reduceIte]; rw [real_inner_self_eq_norm_sq, hu.1 (k + 1), hu.2 (by omega)]; ring
  · by_cases h2 : k + 1 = l
    · subst h2; simp only [h1, ↓reduceIte]
      rw [hu.2 (by omega), real_inner_self_eq_norm_sq, hu.1 (k + 2)]; ring
    · simp only [h1, h2, ↓reduceIte]; rw [hu.2 (by omega), hu.2 (by omega)]; ring

private lemma exWvec_last {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : ℕ → H) (k : ℕ) : exWvec u k (exN k - 1) = u (k + 1) := by
  dsimp only [exWvec]; rw [exPsi_last k, Real.sin_pi_div_two, Real.cos_pi_div_two]; simp

private lemma exWvec_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : ℕ → H) (k j : ℕ) :
    exWvec u k (j + 1) = Real.cos (exDelta k) • exWvec u k j +
      Real.sin (exDelta k) • exUvec u k j := by
  dsimp only [exWvec, exUvec]
  rw [show exPsi k (j + 1) = exPsi k j + exDelta k by dsimp only [exPsi]; push_cast; ring,
    Real.sin_add, Real.cos_add, smul_sub, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  module

private lemma exG_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℕ → H} (hu : Orthonormal ℝ u) (m : ℕ) : ‖exG u m‖ ^ 2 = 1 + exRho m ^ 2 := by
  dsimp only [exG]
  rw [norm_add_sq_real, hu.1 0, norm_smul, Real.norm_of_nonneg (exRho_pos m).le, exWvec_norm hu,
    mul_one, inner_smul_right, exWvec_orth_u0 hu]; ring

private lemma exG_ne_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℕ → H} (hu : Orthonormal ℝ u) (m : ℕ) : exG u m ≠ 0 := fun h0 ↦ by
  have h := exG_norm_sq hu m; rw [h0, norm_zero] at h; nlinarith only [h, sq_nonneg (exRho m)]

private lemma exFam_closed_convex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : ℕ → H) (i : ℕ) : IsClosed (exFam u i) ∧ Convex ℝ (exFam u i) := by
  cases i with
  | zero =>
    refine ⟨isClosed_singleton.preimage (innerSL ℝ (u 0)).continuous,
      fun y₁ hy₁ y₂ hy₂ s t _ _ _ ↦ ?_⟩
    change ⟪u 0, s • y₁ + t • y₂⟫_ℝ = 0
    rw [inner_add_right, inner_smul_right, inner_smul_right, hy₁, hy₂]; ring
  | succ m =>
    refine ⟨isClosed_Iic.preimage (innerSL ℝ (exG u m)).continuous,
      fun y₁ hy₁ y₂ hy₂ s t hs ht _ ↦ ?_⟩
    change ⟪exG u m, s • y₁ + t • y₂⟫_ℝ ≤ 0
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    nlinarith only [hs, ht, show ⟪exG u m, y₁⟫_ℝ ≤ 0 from hy₁, show ⟪exG u m, y₂⟫_ℝ ≤ 0 from hy₂]

private lemma exFam_zero_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : ℕ → H) : (0 : H) ∈ ⋂ i, exFam u i :=
  Set.mem_iInter.mpr fun i ↦ by cases i <;> simp [exFam]

private lemma exFam_proj_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {u : ℕ → H} (hu : Orthonormal ℝ u) (y : H) :
    convexProjection (exFam u 0) y = y - ⟪u 0, y⟫_ℝ • u 0 ∧
    Metric.infDist y (exFam u 0) = |⟪u 0, y⟫_ℝ| := convexProjection_orthHyperplane (hu.1 0) y

private lemma exFam_proj_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {u : ℕ → H} (hu : Orthonormal ℝ u) (m : ℕ) (y : H) :
    convexProjection (exFam u (m + 1)) y =
      y - (max 0 ⟪exG u m, y⟫_ℝ / (1 + exRho m ^ 2)) • exG u m ∧
    Metric.infDist y (exFam u (m + 1)) =
      max 0 ⟪exG u m, y⟫_ℝ / Real.sqrt (1 + exRho m ^ 2) := by
  have h := convexProjection_halfspace (exG_ne_zero hu m) y
  have hn : ‖exG u m‖ = Real.sqrt (1 + exRho m ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), exG_norm_sq hu m]
  rwa [exG_norm_sq hu m, hn] at h

private lemma exFam_attainedMaxDist {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {u : ℕ → H} (hu : Orthonormal ℝ u) : HasAttainedMaxDist (exFam u) := by
  rw [hasAttainedMaxDist_iff]; intro y
  have hbdd := bddAbove_range_infDist_of_mem_iInter (exFam_zero_mem u) y
  by_cases hle : ∀ m : ℕ, Metric.infDist y (exFam u (m + 1)) ≤ Metric.infDist y (exFam u 0)
  · refine ⟨0, le_antisymm (le_ciSup hbdd 0) (ciSup_le fun i ↦ ?_)⟩
    cases i with | zero => exact le_rfl | succ m => exact hle m
  · push Not at hle; obtain ⟨m₀, hm₀⟩ := hle
    have htend : Tendsto (fun m ↦ Metric.infDist y (exFam u (m + 1))) atTop
        (𝓝 (max 0 ⟪u 0, y⟫_ℝ)) := by
      have hv_le : ∀ m, ‖exRho m * ⟪exWvec u (exK m) (exJ m), y⟫_ℝ‖ ≤ exRho m * ‖y‖ := fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exRho_pos m)]
        exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (exRho_pos m).le).trans
          (by rw [exWvec_norm hu, one_mul])
      have hv_zero : Tendsto (fun m ↦ exRho m * ⟪exWvec u (exK m) (exJ m), y⟫_ℝ) atTop (𝓝 0) :=
        squeeze_zero_norm hv_le (by simpa only [zero_mul] using exRho_tendsto_zero.mul_const ‖y‖)
      have hnum : Tendsto (fun m ↦ max 0 (⟪u 0, y⟫_ℝ + exRho m * ⟪exWvec u (exK m) (exJ m), y⟫_ℝ))
          atTop (𝓝 (max 0 ⟪u 0, y⟫_ℝ)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (0 : ℝ))).max
          ((tendsto_const_nhds (x := ⟪u 0, y⟫_ℝ)).add hv_zero)
      have hden : Tendsto (fun m ↦ Real.sqrt (1 + exRho m ^ 2)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun m ↦ 1 + exRho m ^ 2) atTop (𝓝 (1 + 0 ^ 2)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).add (exRho_tendsto_zero.pow 2)
        simpa using h1.sqrt
      have hdiv := hnum.div hden one_ne_zero; simp only [div_one] at hdiv
      exact hdiv.congr fun m ↦ by
        simp only [Pi.div_apply]; rw [(exFam_proj_succ hu m y).2]
        dsimp only [exG]; rw [inner_add_left, real_inner_smul_left]
    have hlim_lt : max 0 ⟪u 0, y⟫_ℝ < Metric.infDist y (exFam u (m₀ + 1)) := by
      have h1 : max 0 ⟪u 0, y⟫_ℝ ≤ |⟪u 0, y⟫_ℝ| := max_le (abs_nonneg _) (le_abs_self _)
      rw [← (exFam_proj_zero hu y).2] at h1; exact lt_of_le_of_lt h1 hm₀
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hlim_lt))
    let M : ℕ := max N (m₀ + 1) + 1
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image (Finset.range M)
      (fun i ↦ Metric.infDist y (exFam u i)) (Finset.nonempty_range_iff.mpr (by omega))
    refine ⟨i₀, le_antisymm (le_ciSup hbdd i₀) (ciSup_le fun i ↦ ?_)⟩
    by_cases hi : i < M
    · exact hi₀_max i (Finset.mem_range.mpr hi)
    · cases i with
      | zero => omega
      | succ m =>
        exact (hN m (by omega)).le.trans (hi₀_max (m₀ + 1) (Finset.mem_range.mpr (by omega)))

private lemma exFam_even_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {u : ℕ → H} (hu : Orthonormal ℝ u) {x : ℕ → H} {α : ℕ → ℕ}
    (hrem : IsRemoteProjectionSeq (exFam u) (fun _ ↦ 1) (u 1) x α) (m : ℕ)
    (hx_u0 : ⟪u 0, x (2 * m)⟫_ℝ = 0) (hx_nn : ∀ l, 0 ≤ ⟪u (l + 1), x (2 * m)⟫_ℝ)
    (hx_span : x (2 * m) ∈ Submodule.span ℝ (Set.range (fun l : ℕ ↦ u (l + 1))))
    (hx_ne0 : x (2 * m) ≠ 0) :
    ∃ q : ℕ, α (2 * m) = q + 1 ∧ α (2 * m + 1) = 0 ∧
      0 < ⟪exWvec u (exK q) (exJ q), x (2 * m)⟫_ℝ ∧
      ⟪exWvec u (exK q) (exJ q), x (2 * m)⟫_ℝ ≤ 2 * exDelta (exK q) ∧
      x (2 * (m + 1)) = x (2 * m) -
        (exRho q ^ 2 / (1 + exRho q ^ 2) * ⟪exWvec u (exK q) (exJ q), x (2 * m)⟫_ℝ) •
          exWvec u (exK q) (exJ q) ∧
      ⟪u 0, x (2 * (m + 1))⟫_ℝ = 0 ∧ (∀ l, 0 ≤ ⟪u (l + 1), x (2 * (m + 1))⟫_ℝ) ∧
      x (2 * (m + 1)) ∈ Submodule.span ℝ (Set.range (fun l : ℕ ↦ u (l + 1))) := by
  have hrem_unp := isRemoteProjectionSeq_iff.mp hrem
  have hx_norm_le : ‖x (2 * m)‖ ≤ 1 := by
    simpa [hrem_unp.1, sub_zero, hu.1 1] using hrem.antitone_norm_sub
      (fun i ↦ (exFam_closed_convex u i).1) (fun i ↦ (exFam_closed_convex u i).2)
      (exFam_zero_mem u) (Nat.zero_le (2 * m))
  set xm : H := x (2 * m)
  let E_span := Submodule.span ℝ (Set.range (fun l : ℕ ↦ u (l + 1)))
  have hbdd := bddAbove_range_infDist_of_mem_iInter (exFam_zero_mem u) xm
  have hα_max : ∀ i, Metric.infDist xm (exFam u i) ≤ Metric.infDist xm (exFam u (α (2 * m))) :=
    fun i ↦ (le_ciSup hbdd i).trans (by simpa only [one_mul] using (hrem_unp.2 (2 * m)).2)
  have hex_pos : ∃ l : ℕ, 0 < ⟪u (l + 1), xm⟫_ℝ := by
    by_contra hnone; push Not at hnone
    have hall0 : ∀ l, ⟪u (l + 1), xm⟫_ℝ = 0 := fun l ↦ le_antisymm (hnone l) (hx_nn l)
    have horth : ∀ z ∈ E_span, ⟪z, xm⟫_ℝ = 0 := fun z hz ↦
      Submodule.span_induction (p := fun z _ ↦ ⟪z, xm⟫_ℝ = 0)
        (by rintro _ ⟨l, rfl⟩; exact hall0 l) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
        (fun _ _ _ hy ↦ by rw [real_inner_smul_left, hy, mul_zero]) hz
    exact hx_ne0 (inner_self_eq_zero.mp (horth xm hx_span))
  obtain ⟨l₀, hl₀⟩ := hex_pos
  let q₀ : ℕ := exBlockStart l₀ + (exN l₀ - 1)
  have hdist_q₀_pos : 0 < Metric.infDist xm (exFam u (q₀ + 1)) := by
    rw [(exFam_proj_succ hu q₀ xm).2, show ⟪exG u q₀, xm⟫_ℝ = exRho q₀ * ⟪u (l₀ + 1), xm⟫_ℝ by
      dsimp only [exG]; rw [inner_add_left, hx_u0, zero_add, real_inner_smul_left,
        exK_block_add (Nat.sub_lt (exN_pos l₀) zero_lt_one),
        exJ_block_add (Nat.sub_lt (exN_pos l₀) zero_lt_one), exWvec_last],
      max_eq_right (mul_pos (exRho_pos q₀) hl₀).le]
    positivity [exRho_pos q₀]
  have hα_pos := lt_of_lt_of_le hdist_q₀_pos (hα_max (q₀ + 1))
  cases hαm : α (2 * m) with
  | zero =>
    rw [hαm, (exFam_proj_zero hu xm).2, hx_u0, abs_zero] at hα_pos
    exact absurd hα_pos (lt_irrefl 0)
  | succ q =>
    rw [hαm] at hα_pos hα_max
    have hinner_gq : ⟪exG u q, xm⟫_ℝ = exRho q * ⟪exWvec u (exK q) (exJ q), xm⟫_ℝ := by
      dsimp only [exG]; rw [inner_add_left, hx_u0, zero_add, real_inner_smul_left]
    have hw_pos : 0 < ⟪exWvec u (exK q) (exJ q), xm⟫_ℝ := by
      rw [(exFam_proj_succ hu q xm).2, hinner_gq] at hα_pos
      by_contra hle
      rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (exRho_pos q).le (not_lt.mp hle)),
        zero_div] at hα_pos; exact lt_irrefl 0 hα_pos
    have hw_le : ⟪exWvec u (exK q) (exJ q), xm⟫_ℝ ≤ 2 * exDelta (exK q) := by
      have hdel_pos := (exDelta_bounds (exK q)).1
      have hdel_le : exDelta (exK q) ≤ Real.pi / 2 := by
        linarith [(exDelta_bounds (exK q)).2, Real.pi_pos]
      have hcos_nn : 0 ≤ Real.cos (exDelta (exK q)) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hdel_le⟩
      have hsin_le : Real.sin (exDelta (exK q)) ≤ exDelta (exK q) := Real.sin_le hdel_pos.le
      have hsin_nn : 0 ≤ Real.sin (exDelta (exK q)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hdel_pos.le (by linarith [Real.pi_pos])
      by_cases hj0 : exJ q = 0
      · have h0 : ⟪exWvec u (exK q) (exJ q), xm⟫_ℝ =
            Real.sin (exDelta (exK q)) * ⟪u (exK q + 1), xm⟫_ℝ -
            Real.cos (exDelta (exK q)) * ⟪u (exK q + 2), xm⟫_ℝ := by
          rw [hj0]; dsimp only [exWvec]
          rw [show exPsi (exK q) 0 = exDelta (exK q) by simp [exPsi], inner_sub_left,
            real_inner_smul_left, real_inner_smul_left]
        have hcs : ⟪u (exK q + 1), xm⟫_ℝ ≤ 1 :=
          (real_inner_le_norm _ _).trans (by rw [hu.1, one_mul]; exact hx_norm_le)
        nlinarith only [h0, hcs, hcos_nn, hsin_le, hsin_nn, hx_nn (exK q + 1), hdel_pos]
      · have hq_pos : 0 < q := by have := exBlockStart_add_exJ q; omega
        set q' : ℕ := q - 1
        have hq'_K : exK q' = exK q := by
          have := exBlockStart_add_exJ q; have := exJ_lt q
          exact exK_eq_of_mem (by omega) (by simp only [exBlockStart]; omega)
        have hq'_J : exJ q' + 1 = exJ q := by
          have := exBlockStart_add_exJ q; have h2 := exBlockStart_add_exJ q'
          rw [hq'_K] at h2; omega
        have hcomp := hα_max (q' + 1)
        rw [(exFam_proj_succ hu q' xm).2, (exFam_proj_succ hu q xm).2, hinner_gq,
          max_eq_right (mul_pos (exRho_pos q) hw_pos).le,
          show ⟪exG u q', xm⟫_ℝ = exRho q' * ⟪exWvec u (exK q) (exJ q'), xm⟫_ℝ by
            dsimp only [exG]; rw [inner_add_left, hx_u0, zero_add, real_inner_smul_left, hq'_K]]
          at hcomp
        have hprev_le : ⟪exWvec u (exK q) (exJ q'), xm⟫_ℝ ≤
            (1 / 2 : ℝ) * ⟪exWvec u (exK q) (exJ q), xm⟫_ℝ := by
          have h1 : exRho q' * ⟪exWvec u (exK q) (exJ q'), xm⟫_ℝ /
              Real.sqrt (1 + exRho q' ^ 2) ≤ exRho q * ⟪exWvec u (exK q) (exJ q), xm⟫_ℝ :=
            ((div_le_div_of_nonneg_right (le_max_right 0 _) (Real.sqrt_nonneg _)).trans hcomp).trans
              ((div_le_div_of_nonneg_left (mul_pos (exRho_pos q) hw_pos).le zero_lt_one
                (sqrt_one_add_exRho_sq_bounds q).1).trans (by rw [div_one]))
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))] at h1
          have hrat : exRho q ≤ exRho q' / 4 := by
            rw [← Nat.sub_add_cancel hq_pos]; exact exRho_succ_le q'
          have hsq2 := (sqrt_one_add_exRho_sq_bounds q').2.2
          have hpos_rhs : 0 ≤ exRho q * ⟪exWvec u (exK q) (exJ q), xm⟫_ℝ :=
            (mul_pos (exRho_pos q) hw_pos).le
          nlinarith only [h1, hrat, hsq2, hpos_rhs, exRho_pos q', hw_pos]
        have hstep_inner : ⟪exWvec u (exK q) (exJ q), xm⟫_ℝ =
            Real.cos (exDelta (exK q)) * ⟪exWvec u (exK q) (exJ q'), xm⟫_ℝ +
            Real.sin (exDelta (exK q)) * ⟪exUvec u (exK q) (exJ q'), xm⟫_ℝ := by
          rw [← hq'_J, exWvec_step, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have hu_le : ⟪exUvec u (exK q) (exJ q'), xm⟫_ℝ ≤ 1 :=
          (real_inner_le_norm _ _).trans (by rw [exUvec_norm hu, one_mul]; exact hx_norm_le)
        have hcos_le := Real.cos_le_one (exDelta (exK q))
        have hterm1 : Real.cos (exDelta (exK q)) * ⟪exWvec u (exK q) (exJ q'), xm⟫_ℝ ≤
            (1 / 2 : ℝ) * ⟪exWvec u (exK q) (exJ q), xm⟫_ℝ := by
          by_cases hneg : ⟪exWvec u (exK q) (exJ q'), xm⟫_ℝ ≤ 0
          · nlinarith only [hcos_nn, hneg, hw_pos]
          · nlinarith only [hcos_nn, hcos_le, hneg, hprev_le, hw_pos]
        nlinarith only [hstep_inner, hterm1, hu_le, hsin_nn, hsin_le]
    set d : ℝ := (exRho q * ⟪exWvec u (exK q) (exJ q), xm⟫_ℝ) / (1 + exRho q ^ 2)
    have hd_pos : 0 < d := by positivity [exRho_pos q]
    have hx_odd : x (2 * m + 1) = xm - d • exG u q := by
      rw [(hrem_unp.2 (2 * m)).1, hαm, (exFam_proj_succ hu q xm).1, hinner_gq,
        max_eq_right (mul_pos (exRho_pos q) hw_pos).le]
    have hodd_u0 : ⟪u 0, x (2 * m + 1)⟫_ℝ = -d := by
      rw [hx_odd, inner_sub_right, hx_u0, zero_sub, inner_smul_right]
      dsimp only [exG]
      rw [inner_add_right, real_inner_self_eq_norm_sq, hu.1 0, inner_smul_right, exWvec_orth_u0 hu]
      ring
    have hodd_strict : ∀ r : ℕ, Metric.infDist (x (2 * m + 1)) (exFam u (r + 1)) < d := fun r ↦ by
      rw [(exFam_proj_succ hu r (x (2 * m + 1))).2]
      have hcomp := hα_max (r + 1)
      rw [(exFam_proj_succ hu r xm).2, (exFam_proj_succ hu q xm).2, hinner_gq,
        max_eq_right (mul_pos (exRho_pos q) hw_pos).le] at hcomp
      have hxm_vr : ⟪exG u r, xm⟫_ℝ ≤ (17 / 16 : ℝ) * d := by
        have h1 := (div_le_div_of_nonneg_right (le_max_right 0 _) (Real.sqrt_nonneg _)).trans hcomp
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))] at h1
        have hsq_pos : 0 < Real.sqrt (1 + exRho q ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hprod : exRho q * ⟪exWvec u (exK q) (exJ q), xm⟫_ℝ / Real.sqrt (1 + exRho q ^ 2) *
            Real.sqrt (1 + exRho r ^ 2) =
            d * (Real.sqrt (1 + exRho q ^ 2) * Real.sqrt (1 + exRho r ^ 2)) := by
          dsimp only [d]; field_simp [hsq_pos.ne']; rw [Real.sq_sqrt (by positivity)]
        rw [hprod] at h1
        have hmul_le : Real.sqrt (1 + exRho q ^ 2) * Real.sqrt (1 + exRho r ^ 2) ≤ 17 / 16 :=
          (mul_le_mul (sqrt_one_add_exRho_sq_bounds q).2.1 (sqrt_one_add_exRho_sq_bounds r).2.1
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans
            (by rw [Real.mul_self_sqrt (by norm_num)])
        nlinarith only [h1, hmul_le, hd_pos]
      have hvv : |exRho q * exRho r * ⟪exWvec u (exK r) (exJ r), exWvec u (exK q) (exJ q)⟫_ℝ| ≤
          1 / 16 := by
        rw [abs_mul, abs_mul, abs_of_pos (exRho_pos q), abs_of_pos (exRho_pos r)]
        have hcs : |⟪exWvec u (exK r) (exJ r), exWvec u (exK q) (exJ q)⟫_ℝ| ≤ 1 :=
          (abs_real_inner_le_norm _ _).trans (by rw [exWvec_norm hu, exWvec_norm hu, mul_one])
        have hprod_le : exRho q * exRho r ≤ 1 / 16 := by
          nlinarith only [exRho_le_quarter q, exRho_le_quarter r, exRho_pos q, exRho_pos r]
        nlinarith only [hcs, hprod_le, exRho_pos q, exRho_pos r,
          abs_nonneg ⟪exWvec u (exK r) (exJ r), exWvec u (exK q) (exJ q)⟫_ℝ]
      have hgg : ⟪exG u r, exG u q⟫_ℝ =
          1 + exRho q * exRho r * ⟪exWvec u (exK r) (exJ r), exWvec u (exK q) (exJ q)⟫_ℝ := by
        dsimp only [exG]
        rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, hu.1 0,
          inner_smul_right, exWvec_orth_u0 hu, real_inner_smul_left,
          real_inner_comm (u 0) (exWvec u (exK r) (exJ r)), exWvec_orth_u0 hu,
          real_inner_smul_left, inner_smul_right]; ring
      have hinner_odd : ⟪exG u r, x (2 * m + 1)⟫_ℝ ≤ (1 / 8 : ℝ) * d := by
        rw [hx_odd, inner_sub_right, inner_smul_right, hgg]
        nlinarith only [hxm_vr, hd_pos, (abs_le.mp hvv).1]
      calc max 0 ⟪exG u r, x (2 * m + 1)⟫_ℝ / Real.sqrt (1 + exRho r ^ 2)
          ≤ ((1 / 8 : ℝ) * d) / 1 := div_le_div₀ (by linarith)
            (max_le (by linarith) hinner_odd) zero_lt_one (sqrt_one_add_exRho_sq_bounds r).1
        _ < d := by linarith
    have hα_odd : α (2 * m + 1) = 0 := by
      cases hα1 : α (2 * m + 1) with
      | zero => rfl
      | succ r =>
        have hbdd1 := bddAbove_range_infDist_of_mem_iInter (exFam_zero_mem u) (x (2 * m + 1))
        have hle0 : Metric.infDist (x (2 * m + 1)) (exFam u 0) ≤
            Metric.infDist (x (2 * m + 1)) (exFam u (r + 1)) := by
          have := (hrem_unp.2 (2 * m + 1)).2; rw [one_mul, hα1] at this
          exact (le_ciSup hbdd1 0).trans this
        rw [(exFam_proj_zero hu _).2, hodd_u0, abs_neg, abs_of_pos hd_pos] at hle0
        exact absurd (lt_of_le_of_lt hle0 (hodd_strict r)) (lt_irrefl d)
    set lam : ℝ := exRho q ^ 2 / (1 + exRho q ^ 2) * ⟪exWvec u (exK q) (exJ q), xm⟫_ℝ
    have hx_next : x (2 * (m + 1)) = xm - lam • exWvec u (exK q) (exJ q) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, (hrem_unp.2 (2 * m + 1)).1, hα_odd,
        (exFam_proj_zero hu _).1, hodd_u0, hx_odd]
      dsimp only [exG, d, lam]
      rw [smul_add, smul_smul, neg_smul, sub_neg_eq_add,
        show exRho q * ⟪exWvec u (exK q) (exJ q), xm⟫_ℝ / (1 + exRho q ^ 2) * exRho q =
          exRho q ^ 2 / (1 + exRho q ^ 2) * ⟪exWvec u (exK q) (exJ q), xm⟫_ℝ by ring]; abel
    have hnext_u0 : ⟪u 0, x (2 * (m + 1))⟫_ℝ = 0 := by
      rw [hx_next, inner_sub_right, hx_u0, inner_smul_right, exWvec_orth_u0 hu]; ring
    have hnext_span : x (2 * (m + 1)) ∈ E_span := by
      rw [hx_next]; refine E_span.sub_mem hx_span (E_span.smul_mem _ ?_); dsimp only [exWvec]
      exact E_span.sub_mem (E_span.smul_mem _ (Submodule.subset_span ⟨exK q, rfl⟩))
        (E_span.smul_mem _ (Submodule.subset_span ⟨exK q + 1, rfl⟩))
    have hnext_nn : ∀ l, 0 ≤ ⟪u (l + 1), x (2 * (m + 1))⟫_ℝ := fun l ↦ by
      rw [hx_next, inner_sub_right, inner_smul_right, exWvec_inner_u hu]
      have hlam_pos : 0 < lam := by positivity [exRho_pos q]
      have hlam_le : lam ≤ ⟪exWvec u (exK q) (exJ q), xm⟫_ℝ := by
        have hfac : exRho q ^ 2 / (1 + exRho q ^ 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        nlinarith only [hfac, hw_pos]
      have hpsi := exPsi_bounds (exJ_lt q)
      have hsin_nn : 0 ≤ Real.sin (exPsi (exK q) (exJ q)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (le_trans (exDelta_bounds _).1.le hpsi.1)
          (by linarith [hpsi.2, Real.pi_pos])
      have hcos_nn : 0 ≤ Real.cos (exPsi (exK q) (exJ q)) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [(exDelta_bounds (exK q)).1, hpsi.1, Real.pi_pos],
          hpsi.2⟩
      by_cases h1 : exK q = l
      · have h2 : l + 1 ≠ l := by omega
        simp only [h1, h2, ↓reduceIte, sub_zero]
        have hxw : ⟪exWvec u (exK q) (exJ q), xm⟫_ℝ =
            Real.sin (exPsi (exK q) (exJ q)) * ⟪u (exK q + 1), xm⟫_ℝ -
            Real.cos (exPsi (exK q) (exJ q)) * ⟪u (exK q + 2), xm⟫_ℝ := by
          dsimp only [exWvec]; rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
        rw [h1] at hxw hsin_nn hcos_nn hlam_le
        have hsin_sq : Real.sin (exPsi l (exJ q)) ^ 2 ≤ 1 := by
          nlinarith only [Real.sin_sq_add_cos_sq (exPsi l (exJ q)),
            sq_nonneg (Real.cos (exPsi l (exJ q)))]
        have hsc_nn : 0 ≤ Real.sin (exPsi l (exJ q)) * Real.cos (exPsi l (exJ q)) :=
          mul_nonneg hsin_nn hcos_nn
        have h1' : lam * Real.sin (exPsi l (exJ q)) ≤
            ⟪exWvec u l (exJ q), xm⟫_ℝ * Real.sin (exPsi l (exJ q)) :=
          mul_le_mul_of_nonneg_right hlam_le hsin_nn
        rw [hxw] at h1'
        nlinarith only [h1', hsin_sq, hsc_nn, hx_nn l, hx_nn (l + 1)]
      · by_cases h2 : exK q + 1 = l
        · simp only [h1, h2, ↓reduceIte, zero_sub]; nlinarith only [hlam_pos, hcos_nn, hx_nn l]
        · simp only [h1, h2, ↓reduceIte, sub_self, mul_zero, sub_zero]; exact hx_nn l
    exact ⟨q, rfl, hα_odd, hw_pos, hw_le, hx_next, hnext_u0, hnext_nn, hnext_span⟩

private lemma exFam_energy_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {u : ℕ → H} (hu : Orthonormal ℝ u) {x : ℕ → H} {α : ℕ → ℕ}
    (hrem : IsRemoteProjectionSeq (exFam u) (fun _ ↦ 1) (u 1) x α) (M : ℕ)
    (hx_u0 : ∀ m ≤ M, ⟪u 0, x (2 * m)⟫_ℝ = 0)
    (hx_nn : ∀ m ≤ M + 1, ∀ l, 0 ≤ ⟪u (l + 1), x (2 * m)⟫_ℝ)
    (hstep : ∀ m < M + 1,
      let q := α (2 * m) - 1
      α (2 * m) = q + 1 ∧ 0 < ⟪exWvec u (exK q) (exJ q), x (2 * m)⟫_ℝ ∧
      ⟪exWvec u (exK q) (exJ q), x (2 * m)⟫_ℝ ≤ 2 * exDelta (exK q) ∧
      x (2 * (m + 1)) = x (2 * m) -
        (exRho q ^ 2 / (1 + exRho q ^ 2) * ⟪exWvec u (exK q) (exJ q), x (2 * m)⟫_ℝ) •
          exWvec u (exK q) (exJ q)) :
    (1 / 2 : ℝ) ≤ ‖x (2 * (M + 1))‖ ^ 2 := by
  have hrem_unp := isRemoteProjectionSeq_iff.mp hrem
  have hx_norm_le : ∀ n, ‖x n‖ ≤ 1 := fun n ↦ by
    simpa [hrem_unp.1, sub_zero, hu.1 1] using hrem.antitone_norm_sub
      (fun i ↦ (exFam_closed_convex u i).1) (fun i ↦ (exFam_closed_convex u i).2)
      (exFam_zero_mem u) (Nat.zero_le n)
  let qf : ℕ → ℕ := fun m ↦ α (2 * m) - 1
  let kf : ℕ → ℕ := fun m ↦ exK (qf m)
  let jf : ℕ → ℕ := fun m ↦ exJ (qf m)
  let lamf : ℕ → ℝ := fun m ↦
    exRho (qf m) ^ 2 / (1 + exRho (qf m) ^ 2) * ⟪exWvec u (kf m) (jf m), x (2 * m)⟫_ℝ
  have hlam_nn : ∀ m < M + 1, 0 ≤ lamf m := fun m hm ↦
    mul_nonneg (by positivity [exRho_pos (qf m)]) (hstep m hm).2.1.le
  have hcoord_tel : ∀ a b : ℕ, a ≤ b → b ≤ M + 1 → ∀ l : ℕ,
      ⟪u (l + 1), x (2 * b)⟫_ℝ - ⟪u (l + 1), x (2 * a)⟫_ℝ =
        (∑ m ∈ (Finset.Ico a b).filter (fun m ↦ kf m + 1 = l),
          lamf m * Real.cos (exPsi (kf m) (jf m))) -
        (∑ m ∈ (Finset.Ico a b).filter (fun m ↦ kf m = l),
          lamf m * Real.sin (exPsi (kf m) (jf m))) := fun a b hab hb l ↦ by
    rw [← Finset.sum_Ico_sub (fun m ↦ ⟪u (l + 1), x (2 * m)⟫_ℝ) hab,
      Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [(hstep m (lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hb)).2.2.2, inner_sub_right,
      inner_smul_right, exWvec_inner_u hu]
    split_ifs <;> ring
  have hsin_lb : ∀ (s : Finset ℕ) (l : ℕ), (∀ m ∈ s, m < M + 1) →
      (1 / (exN l : ℝ)) * ∑ m ∈ s.filter (fun m ↦ kf m = l), lamf m ≤
      ∑ m ∈ s.filter (fun m ↦ kf m = l), lamf m * Real.sin (exPsi (kf m) (jf m)) := fun s l hs ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ ?_
    have hmk : kf m = l := (Finset.mem_filter.mp hm).2
    have hjlt : jf m < exN l := by rw [← hmk]; exact exJ_lt (qf m)
    have hpsi := exPsi_bounds hjlt
    have hsin_ge : 1 / (exN l : ℝ) ≤ Real.sin (exPsi (kf m) (jf m)) := by
      rw [hmk]; exact (inv_exN_le_sin_exDelta l).trans (Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [(exDelta_bounds l).1, Real.pi_pos]) hpsi.2 hpsi.1)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hsin_ge (hlam_nn m (hs m (Finset.mem_filter.mp hm).1))
  have hcos_le : ∀ (s : Finset ℕ) (l : ℕ), (∀ m ∈ s, m < M + 1) →
      ∑ m ∈ s.filter (fun m ↦ kf m = l), lamf m * Real.cos (exPsi (kf m) (jf m)) ≤
      ∑ m ∈ s.filter (fun m ↦ kf m = l), lamf m := fun s l hs ↦
    Finset.sum_le_sum fun m hm ↦
      mul_le_of_le_one_right (hlam_nn m (hs m (Finset.mem_filter.mp hm).1)) (Real.cos_le_one _)
  have hI_prefix : ∀ (k N : ℕ), N ≤ M + 1 → (∀ m < N, kf m ≤ k) →
      ∑ m ∈ (Finset.range N).filter (fun m ↦ kf m = k),
        lamf m * Real.cos (exPsi (kf m) (jf m)) ≤ 1 := fun k N hN hle ↦ by
    have htel := hcoord_tel 0 N (Nat.zero_le _) hN (k + 1)
    have hemp : (Finset.Ico 0 N).filter (fun m ↦ kf m = k + 1) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun m hm ↦ by have := hle m (Finset.mem_Ico.mp hm).2; omega
    have hfeq : (Finset.Ico 0 N).filter (fun m ↦ kf m + 1 = k + 1) =
        (Finset.range N).filter (fun m ↦ kf m = k) := by ext m; simp [Finset.mem_range]
    rw [hemp, Finset.sum_empty, sub_zero, hfeq, hrem_unp.1, hu.2 (by omega), sub_zero] at htel
    rw [← htel]
    exact (real_inner_le_norm _ _).trans (by rw [hu.1, one_mul]; exact hx_norm_le _)
  have hI_le : ∀ k : ℕ, ∑ m ∈ (Finset.range (M + 1)).filter (fun m ↦ kf m = k),
      lamf m * Real.cos (exPsi (kf m) (jf m)) ≤ 2 := fun k ↦ by
    by_cases hex : ∃ m < M + 1, k < kf m
    · set Mk : ℕ := Nat.find hex
      have hMk_lt : Mk < M + 1 := (Nat.find_spec hex).1
      have hMk_gt : k < kf Mk := (Nat.find_spec hex).2
      have hpart1 := hI_prefix k Mk hMk_lt.le fun m hm ↦ by
        have := Nat.find_min hex hm; push Not at this; exact this (lt_trans hm hMk_lt)
      set η : ℝ := 2 * (exRho (exBlockStart (k + 1)) / exRho (exBlockStart (k + 1) - 1))
      have hc_Mk_le : ∀ l ≤ k, ⟪u (l + 1), x (2 * Mk)⟫_ℝ ≤ η := fun l hl ↦ by
        set ql : ℕ := exBlockStart (l + 1) - 1
        have hql_eq : ql = exBlockStart l + (exN l - 1) := by
          dsimp only [ql, exBlockStart]; have := exN_pos l; omega
        have hbdd := bddAbove_range_infDist_of_mem_iInter (exFam_zero_mem u) (x (2 * Mk))
        have hmax : Metric.infDist (x (2 * Mk)) (exFam u (ql + 1)) ≤
            Metric.infDist (x (2 * Mk)) (exFam u (qf Mk + 1)) := by
          have := (hrem_unp.2 (2 * Mk)).2; rw [one_mul, (hstep Mk hMk_lt).1] at this
          exact (le_ciSup hbdd (ql + 1)).trans this
        have hMk_u0 := hx_u0 Mk (Nat.lt_succ_iff.mp hMk_lt)
        rw [(exFam_proj_succ hu ql _).2, (exFam_proj_succ hu (qf Mk) _).2,
          show ⟪exG u ql, x (2 * Mk)⟫_ℝ = exRho ql * ⟪u (l + 1), x (2 * Mk)⟫_ℝ by
            dsimp only [exG]; rw [inner_add_left, hMk_u0, zero_add, real_inner_smul_left, hql_eq,
              exK_block_add (Nat.sub_lt (exN_pos l) zero_lt_one),
              exJ_block_add (Nat.sub_lt (exN_pos l) zero_lt_one), exWvec_last],
          show ⟪exG u (qf Mk), x (2 * Mk)⟫_ℝ =
              exRho (qf Mk) * ⟪exWvec u (kf Mk) (jf Mk), x (2 * Mk)⟫_ℝ by
            dsimp only [exG]; rw [inner_add_left, hMk_u0, zero_add, real_inner_smul_left],
          max_eq_right (mul_nonneg (exRho_pos ql).le (hx_nn Mk hMk_lt.le l)),
          max_eq_right (mul_pos (exRho_pos (qf Mk)) (hstep Mk hMk_lt).2.1).le] at hmax
        have hw1 : ⟪exWvec u (kf Mk) (jf Mk), x (2 * Mk)⟫_ℝ ≤ 1 :=
          (real_inner_le_norm _ _).trans (by rw [exWvec_norm hu, one_mul]; exact hx_norm_le _)
        have hw_le1 : exRho (qf Mk) * ⟪exWvec u (kf Mk) (jf Mk), x (2 * Mk)⟫_ℝ ≤ exRho (qf Mk) :=
          (mul_le_mul_of_nonneg_left hw1 (exRho_pos (qf Mk)).le).trans (by rw [mul_one])
        have h1 : exRho ql * ⟪u (l + 1), x (2 * Mk)⟫_ℝ / 2 ≤ exRho (qf Mk) :=
          ((div_le_div_of_nonneg_left (mul_nonneg (exRho_pos ql).le (hx_nn Mk hMk_lt.le l))
            (Real.sqrt_pos.mpr (by positivity)) (sqrt_one_add_exRho_sq_bounds ql).2.2).trans
            hmax).trans ((div_le_div₀ (exRho_pos (qf Mk)).le hw_le1 zero_lt_one
              (sqrt_one_add_exRho_sq_bounds (qf Mk)).1).trans (by rw [div_one]))
        have hbl : exBlockStart (l + 1) ≤ exBlockStart (k + 1) :=
          exBlockStart_strictMono.monotone (Nat.succ_le_succ hl)
        have hrho_lo : exRho (exBlockStart (k + 1) - 1) ≤ exRho ql :=
          exRho_antitone (by dsimp only [ql]; omega)
        have hrho_hi : exRho (qf Mk) ≤ exRho (exBlockStart (k + 1)) :=
          exRho_antitone (le_trans (exBlockStart_strictMono.monotone (Nat.succ_le_of_lt hMk_gt))
            (exBlockStart_exK_le (qf Mk)))
        dsimp only [η]
        rw [← mul_div_assoc, le_div_iff₀ (exRho_pos (exBlockStart (k + 1) - 1))]
        nlinarith only [h1, hrho_lo, hrho_hi, hx_nn Mk hMk_lt.le l]
      have hT_le : ∀ l ≤ k, ∑ m ∈ (Finset.Ico Mk (M + 1)).filter (fun m ↦ kf m = l), lamf m ≤
          exA l * η := fun l hl ↦ by
        have hIco : ∀ m ∈ Finset.Ico Mk (M + 1), m < M + 1 := fun m hm ↦ (Finset.mem_Ico.mp hm).2
        induction l with
        | zero =>
          have htel := hcoord_tel Mk (M + 1) hMk_lt.le le_rfl 0
          have hemp : (Finset.Ico Mk (M + 1)).filter (fun m ↦ kf m + 1 = 0) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun m _ ↦ by omega
          rw [hemp, Finset.sum_empty, zero_sub] at htel
          have hbound : 1 / (exN 0 : ℝ) *
              ∑ m ∈ (Finset.Ico Mk (M + 1)).filter (fun m ↦ kf m = 0), lamf m ≤ η :=
            (hsin_lb _ 0 hIco).trans (by
              linarith [htel, hx_nn (M + 1) le_rfl 0, hc_Mk_le 0 (Nat.zero_le k)])
          have hNpos : (0 : ℝ) < exN 0 := by exact_mod_cast exN_pos 0
          have hmul := mul_le_mul_of_nonneg_left hbound hNpos.le
          rwa [show (exN 0 : ℝ) * (1 / (exN 0 : ℝ) *
            ∑ m ∈ (Finset.Ico Mk (M + 1)).filter (fun m ↦ kf m = 0), lamf m) =
            ∑ m ∈ (Finset.Ico Mk (M + 1)).filter (fun m ↦ kf m = 0), lamf m by
              field_simp [hNpos.ne']] at hmul
        | succ l ihl =>
          have htel := hcoord_tel Mk (M + 1) hMk_lt.le le_rfl (l + 1)
          have hfeq : (Finset.Ico Mk (M + 1)).filter (fun m ↦ kf m + 1 = l + 1) =
              (Finset.Ico Mk (M + 1)).filter (fun m ↦ kf m = l) := by ext m; simp
          rw [hfeq] at htel
          have hbound : 1 / (exN (l + 1) : ℝ) *
              ∑ m ∈ (Finset.Ico Mk (M + 1)).filter (fun m ↦ kf m = l + 1), lamf m ≤
              (1 + exA l) * η :=
            (hsin_lb _ (l + 1) hIco).trans (by
              linarith [htel, hx_nn (M + 1) le_rfl (l + 1), hc_Mk_le (l + 1) hl,
                hcos_le _ l hIco, ihl (Nat.le_of_succ_le hl)])
          have hNpos : (0 : ℝ) < exN (l + 1) := by exact_mod_cast exN_pos (l + 1)
          have hmul := mul_le_mul_of_nonneg_left hbound hNpos.le
          rwa [show (exN (l + 1) : ℝ) * (1 / (exN (l + 1) : ℝ) *
            ∑ m ∈ (Finset.Ico Mk (M + 1)).filter (fun m ↦ kf m = l + 1), lamf m) =
            ∑ m ∈ (Finset.Ico Mk (M + 1)).filter (fun m ↦ kf m = l + 1), lamf m by
              field_simp [hNpos.ne'],
            show (exN (l + 1) : ℝ) * ((1 + exA l) * η) = exA (l + 1) * η by
              dsimp only [exA]; ring] at hmul
      have hpart2 : ∑ m ∈ (Finset.Ico Mk (M + 1)).filter (fun m ↦ kf m = k),
          lamf m * Real.cos (exPsi (kf m) (jf m)) ≤ 1 :=
        (hcos_le _ k (fun m hm ↦ (Finset.mem_Ico.mp hm).2)).trans
          ((hT_le k le_rfl).trans (by linarith [exRho_block_ratio k]))
      have hunion : Finset.range (M + 1) = Finset.range Mk ∪ Finset.Ico Mk (M + 1) := by
        ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range Mk) (Finset.Ico Mk (M + 1)) :=
        Finset.disjoint_left.mpr fun m h1 h2 ↦ by
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [hunion, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
      linarith
    · push Not at hex; linarith [hI_prefix k (M + 1) le_rfl hex]
  have hD_le : ∀ k : ℕ, ∑ m ∈ (Finset.range (M + 1)).filter (fun m ↦ kf m = k),
      lamf m * Real.sin (exPsi (kf m) (jf m)) ≤ 2 := fun k ↦ by
    have htel := hcoord_tel 0 (M + 1) (Nat.zero_le _) le_rfl k
    rw [show (Finset.Ico 0 (M + 1)).filter (fun m ↦ kf m = k) =
        (Finset.range (M + 1)).filter (fun m ↦ kf m = k) by ext m; simp [Finset.mem_range]] at htel
    cases k with
    | zero =>
      rw [show (Finset.Ico 0 (M + 1)).filter (fun m ↦ kf m + 1 = 0) = ∅ from
        Finset.filter_eq_empty_iff.mpr fun m _ ↦ by omega, Finset.sum_empty, zero_sub,
        hrem_unp.1, real_inner_self_eq_norm_sq, hu.1 1] at htel
      linarith [hx_nn (M + 1) le_rfl 0]
    | succ k' =>
      rw [show (Finset.Ico 0 (M + 1)).filter (fun m ↦ kf m + 1 = k' + 1) =
        (Finset.range (M + 1)).filter (fun m ↦ kf m = k') by ext m; simp [Finset.mem_range],
        hrem_unp.1, hu.2 (by omega), sub_zero] at htel
      linarith [hI_le k', hx_nn (M + 1) le_rfl (k' + 1)]
  have hlam_sum_le : ∀ k : ℕ, ∑ m ∈ (Finset.range (M + 1)).filter (fun m ↦ kf m = k), lamf m ≤ 4 :=
    fun k ↦ by
      have h1 : ∑ m ∈ (Finset.range (M + 1)).filter (fun m ↦ kf m = k), lamf m ≤
          (∑ m ∈ (Finset.range (M + 1)).filter (fun m ↦ kf m = k),
            lamf m * Real.sin (exPsi (kf m) (jf m))) +
          (∑ m ∈ (Finset.range (M + 1)).filter (fun m ↦ kf m = k),
            lamf m * Real.cos (exPsi (kf m) (jf m))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hpsi := exPsi_bounds (exJ_lt (qf m))
        have hsin_nn : 0 ≤ Real.sin (exPsi (kf m) (jf m)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (le_trans (exDelta_bounds _).1.le hpsi.1)
            (by linarith [hpsi.2, Real.pi_pos])
        have hcos_nn : 0 ≤ Real.cos (exPsi (kf m) (jf m)) :=
          Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [(exDelta_bounds (kf m)).1, hpsi.1, Real.pi_pos], hpsi.2⟩
        have hsc : 1 ≤ Real.sin (exPsi (kf m) (jf m)) + Real.cos (exPsi (kf m) (jf m)) := by
          nlinarith only [Real.sin_sq_add_cos_sq (exPsi (kf m) (jf m)), hsin_nn, hcos_nn]
        nlinarith only [hsc, hlam_nn m (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)]
      linarith [hD_le k, hI_le k]
  have htel_norm : 1 - ‖x (2 * (M + 1))‖ ^ 2 =
      ∑ m ∈ Finset.range (M + 1), (‖x (2 * m)‖ ^ 2 - ‖x (2 * (m + 1))‖ ^ 2) := by
    have h := Finset.sum_range_sub (fun m ↦ -‖x (2 * m)‖ ^ 2) (M + 1)
    have hsum : ∑ m ∈ Finset.range (M + 1), (-‖x (2 * (m + 1))‖ ^ 2 - -‖x (2 * m)‖ ^ 2) =
        ∑ m ∈ Finset.range (M + 1), (‖x (2 * m)‖ ^ 2 - ‖x (2 * (m + 1))‖ ^ 2) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have h0 : ‖x 0‖ ^ 2 = 1 := by rw [hrem_unp.1, hu.1 1]; norm_num
    linarith
  let Kmax : ℕ := (Finset.range (M + 1)).sup kf + 1
  have hloss : 1 - ‖x (2 * (M + 1))‖ ^ 2 ≤ Real.pi / 8 := by
    rw [htel_norm]
    calc ∑ m ∈ Finset.range (M + 1), (‖x (2 * m)‖ ^ 2 - ‖x (2 * (m + 1))‖ ^ 2)
        ≤ ∑ m ∈ Finset.range (M + 1), 4 * exDelta (kf m) * lamf m :=
          Finset.sum_le_sum fun m hm ↦ by
            have hmlt := Finset.mem_range.mp hm
            rw [(hstep m hmlt).2.2.2, norm_sub_sq_real, norm_smul, exWvec_norm hu, mul_one,
              inner_smul_right, real_inner_comm (exWvec u (kf m) (jf m)) (x (2 * m))]
            nlinarith only [(hstep m hmlt).2.2.1, hlam_nn m hmlt, sq_nonneg ‖lamf m‖]
      _ = ∑ k ∈ Finset.range Kmax, ∑ m ∈ (Finset.range (M + 1)).filter (fun m ↦ kf m = k),
            4 * exDelta (kf m) * lamf m :=
          (Finset.sum_fiberwise_of_maps_to
            (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := kf) hm)))
            _).symm
      _ = ∑ k ∈ Finset.range Kmax, 4 * exDelta k *
            ∑ m ∈ (Finset.range (M + 1)).filter (fun m ↦ kf m = k), lamf m :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m hm ↦ by
              rw [(Finset.mem_filter.mp hm).2]
      _ ≤ ∑ k ∈ Finset.range Kmax, 4 * exDelta k * 4 := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hlam_sum_le k) (by positivity [(exDelta_bounds k).1])
      _ = 16 * ∑ k ∈ Finset.range Kmax, exDelta k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 16 * (Real.pi / 128) := mul_le_mul_of_nonneg_left (sum_exDelta_le Kmax) (by norm_num)
      _ = Real.pi / 8 := by ring
  linarith [Real.pi_lt_four]

private lemma exFam_exists_quasiSymm_point {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {u : ℕ → H} (hu : Orthonormal ℝ u) :
    ∃ a : H, a ∈ (⋂ i, exFam u i) ∧ ∀ i, IsQuasiSymmetricAt (exFam u i) a := by
  have ha_sum : Summable (fun k : ℕ ↦ exCoord k • u (k + 1)) :=
    Summable.of_norm_bounded
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) fun k ↦ by
        rw [norm_smul, Real.norm_eq_abs, hu.1 (k + 1), mul_one]; exact abs_exCoord_le k
  set a : H := ∑' k : ℕ, exCoord k • u (k + 1)
  have ha_u0 : ⟪u 0, a⟫_ℝ = 0 := by
    have h1 := (innerSL ℝ (u 0)).map_tsum ha_sum
    have h2 : ∀ k, (innerSL ℝ (u 0)) (exCoord k • u (k + 1)) = 0 := fun k ↦ by
      rw [innerSL_apply_apply, inner_smul_right, hu.2 (by omega), mul_zero]
    simp_rw [h2, tsum_zero] at h1; exact h1
  have ha_ul : ∀ l : ℕ, ⟪u (l + 1), a⟫_ℝ = exCoord l := fun l ↦ by
    have h1 := (innerSL ℝ (u (l + 1))).map_tsum ha_sum
    have h2 : ∀ k, (innerSL ℝ (u (l + 1))) (exCoord k • u (k + 1)) =
        if k = l then exCoord l else 0 := fun k ↦ by
      rw [innerSL_apply_apply, inner_smul_right]
      by_cases hkl : k = l
      · subst hkl; simp [hu.1 (k + 1)]
      · simp only [hkl, ↓reduceIte]; rw [hu.2 (by omega), mul_zero]
    simp_rw [h2, tsum_ite_eq] at h1; exact h1
  have ha_gm_neg : ∀ m : ℕ, ⟪exG u m, a⟫_ℝ < 0 := fun m ↦ by
    dsimp only [exG]; rw [inner_add_left, ha_u0, zero_add, real_inner_smul_left]
    refine mul_neg_of_pos_of_neg (exRho_pos m) ?_
    set k := exK m; set j := exJ m; dsimp only [exWvec]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, ha_ul k, ha_ul (k + 1)]
    have hpsi := exPsi_bounds (exJ_lt m)
    have hcos_pos : 0 < Real.cos (exDelta k / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(exDelta_bounds k).1, Real.pi_pos],
        by linarith [(exDelta_bounds k).2, Real.pi_pos]⟩
    have hsin_pos : 0 < Real.sin (exPsi k j - exDelta k / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hpsi.1, (exDelta_bounds k).1])
        (by linarith [hpsi.2, (exDelta_bounds k).1, Real.pi_pos])
    rw [show exCoord (k + 1) = exCoord k * Real.tan (exDelta k / 2) from rfl,
      show Real.sin (exPsi k j) * exCoord k -
          Real.cos (exPsi k j) * (exCoord k * Real.tan (exDelta k / 2)) =
        exCoord k * (Real.sin (exPsi k j - exDelta k / 2) / Real.cos (exDelta k / 2)) by
        rw [Real.tan_eq_sin_div_cos, Real.sin_sub]; field_simp [hcos_pos.ne']]
    exact mul_neg_of_neg_of_pos (exCoord_neg k) (div_pos hsin_pos hcos_pos)
  have ha_mem : a ∈ ⋂ i, exFam u i := Set.mem_iInter.mpr fun i ↦ by
    cases i with | zero => exact ha_u0 | succ m => exact (ha_gm_neg m).le
  refine ⟨a, ha_mem, fun i ↦ ?_⟩
  rw [isQuasiSymmetricAt_iff, isQuasiSymmetric_iff]
  refine ⟨⟨a, Set.mem_iInter.mp ha_mem i, sub_self a⟩, fun r hr ↦ ?_⟩
  cases i with
  | zero =>
    refine ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
    rintro _ ⟨⟨z, hz, rfl⟩, _⟩
    refine ⟨(2 : ℝ) • a - z, ?_, by rw [neg_smul, one_smul]; module⟩
    change ⟪u 0, (2 : ℝ) • a - z⟫_ℝ = 0
    rw [inner_sub_right, inner_smul_right, ha_u0, hz]; ring
  | succ m =>
    set δ : ℝ := -⟪exG u m, a⟫_ℝ
    have hδ_pos : 0 < δ := neg_pos.mpr (ha_gm_neg m)
    have hgn_pos : 0 < ‖exG u m‖ := norm_pos_iff.mpr (exG_ne_zero hu m)
    set θ : ℝ := min 1 (δ / (r * ‖exG u m‖))
    have hθ_pos : 0 < θ := lt_min zero_lt_one (div_pos hδ_pos (mul_pos hr hgn_pos))
    refine ⟨θ, ⟨hθ_pos, min_le_left _ _⟩, fun y ⟨_, hyB⟩ ↦ ?_⟩
    have hyn : ‖y‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hyB
    refine ⟨a - θ • y, ?_, by dsimp only; rw [neg_smul]; abel⟩
    change ⟪exG u m, a - θ • y⟫_ℝ ≤ 0; rw [inner_sub_right, inner_smul_right]
    have hcs : |⟪exG u m, y⟫_ℝ| ≤ r * ‖exG u m‖ :=
      (abs_real_inner_le_norm (exG u m) y).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hyn hgn_pos.le)
    have hθ_le : θ * (r * ‖exG u m‖) ≤ δ :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_pos hr hgn_pos).le).trans
        (by rw [div_mul_cancel₀ δ (mul_pos hr hgn_pos).ne'])
    nlinarith only [hθ_pos, hθ_le, (abs_le.mp hcs).1]

/-- **Example 2 (`\label{nunifsym}`, `main.tex:447-491`)**: In any infinite-dimensional real
Hilbert space `H`, there exists a countable family `C : ℕ → Set H` of closed, convex,
quasi-symmetric sets with `0 ∈ ⋂ i, C i` and attained maximum distance (`HasAttainedMaxDist C`)
such that a sequence of remotest projections (`t_n ≡ 1`) fails to converge in norm. -/
theorem example_nunifsym {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hinf : ¬ FiniteDimensional ℝ H) :
    ∃ (C : ℕ → Set H) (x₀ : H) (x : ℕ → H) (α : ℕ → ℕ),
      (∀ i, IsClosed (C i) ∧ Convex ℝ (C i)) ∧
      (0 : H) ∈ (⋂ i, C i) ∧
      (∀ i, IsQuasiSymmetric (C i)) ∧
      HasAttainedMaxDist C ∧
      IsRemoteProjectionSeq C (fun _ ↦ 1) x₀ x α ∧
      ¬ ∃ w : H, Tendsto x atTop (𝓝 w) := by
  obtain ⟨u, hu⟩ := exists_orthonormal_nat hinf
  have hatt : HasAttainedMaxDist (exFam u) := exFam_attainedMaxDist hu
  choose pick hpick using (hasAttainedMaxDist_iff.mp hatt)
  let x : ℕ → H := Nat.rec (u 1) fun _ prev ↦ convexProjection (exFam u (pick prev)) prev
  let α : ℕ → ℕ := fun n ↦ pick (x n)
  have hrem0 : IsRemoteProjectionSeq (exFam u) (fun _ ↦ 1) (u 1) x α :=
    isRemoteProjectionSeq_iff.mpr ⟨rfl, fun n ↦ ⟨rfl, by rw [one_mul, hpick (x n)]⟩⟩
  let E_span := Submodule.span ℝ (Set.range (fun l : ℕ ↦ u (l + 1)))
  have hmain_ind : ∀ M : ℕ, ∀ m ≤ M,
      ⟪u 0, x (2 * m)⟫_ℝ = 0 ∧ (∀ l, 0 ≤ ⟪u (l + 1), x (2 * m)⟫_ℝ) ∧
      x (2 * m) ∈ E_span ∧ (1 / 2 : ℝ) ≤ ‖x (2 * m)‖ ^ 2 := by
    intro M; induction M with
    | zero =>
      intro m hm; obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
      refine ⟨hu.2 (by omega), fun l ↦ ?_, Submodule.subset_span ⟨0, rfl⟩,
        by change (1 / 2 : ℝ) ≤ ‖u 1‖ ^ 2; rw [hu.1 1]; norm_num⟩
      change 0 ≤ ⟪u (l + 1), u 1⟫_ℝ
      by_cases hl : l = 0
      · subst hl; rw [real_inner_self_eq_norm_sq, hu.1 1]; norm_num
      · rw [hu.2 (by omega)]
    | succ M ih =>
      have hsteps := fun m (hm : m ≤ M) ↦
        let ⟨h1, h2, h3, h4⟩ := ih m hm
        exFam_even_step hu hrem0 m h1 h2 h3
          (fun h0 ↦ by rw [h0, norm_zero] at h4; norm_num at h4)
      intro m hm
      by_cases hm_le : m ≤ M
      · exact ih m hm_le
      · obtain rfl : m = M + 1 := by omega
        obtain ⟨_, _, _, _, _, _, hM1_u0, hM1_nn, hM1_sp⟩ := hsteps M le_rfl
        refine ⟨hM1_u0, hM1_nn, hM1_sp, exFam_energy_bound hu hrem0 M
          (fun m hm ↦ (ih m hm).1)
          (fun m hm l ↦ if h : m ≤ M then (ih m h).2.1 l else (by omega : m = M + 1) ▸ hM1_nn l)
          (fun m hm ↦ by
            obtain ⟨q, hαq, _, hw_pos, hw_le, hx_next, _, _, _⟩ := hsteps m (Nat.lt_succ_iff.mp hm)
            have hq : α (2 * m) - 1 = q := by omega
            exact ⟨by omega, hq ▸ hw_pos, hq ▸ hw_le, hq ▸ hx_next⟩)⟩
  have hx_not_conv : ¬ ∃ w : H, Tendsto x atTop (𝓝 w) := by
    rintro ⟨w, hw⟩
    have hw_even : Tendsto (fun m ↦ x (2 * m)) atTop (𝓝 w) :=
      hw.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left 2 h)
        fun b ↦ ⟨b, by omega⟩)
    have hw_mem : ∀ i : ℕ, w ∈ exFam u i := fun i ↦ by
      have hstep_zero : Tendsto (fun n ↦ ‖x n - x (n + 1)‖) atTop (𝓝 0) := by
        simpa [Real.sqrt_sq (norm_nonneg _)] using (hrem0.summable_step_norm_sq
          (fun j ↦ (exFam_closed_convex u j).1) (fun j ↦ (exFam_closed_convex u j).2)
          (exFam_zero_mem u)).tendsto_atTop_zero.sqrt
      have hdist_zero : Tendsto (fun n ↦ Metric.infDist (x n) (exFam u i)) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun n ↦ by
          have h2 := ((isRemoteProjectionSeq_iff.mp hrem0).2 n).2
          rw [one_mul, ← hrem0.norm_step_eq_infDist (fun j ↦ (exFam_closed_convex u j).1)
            (fun j ↦ (exFam_closed_convex u j).2)
            (fun j ↦ ⟨0, Set.mem_iInter.mp (exFam_zero_mem u) j⟩) n] at h2
          exact (le_ciSup (bddAbove_range_infDist_of_mem_iInter (exFam_zero_mem u) (x n)) i).trans
            h2) hstep_zero
      exact ((exFam_closed_convex u i).1.mem_iff_infDist_zero
        ⟨0, Set.mem_iInter.mp (exFam_zero_mem u) i⟩).mpr (tendsto_nhds_unique
          ((Metric.continuous_infDist_pt (exFam u i)).continuousAt.tendsto.comp hw) hdist_zero)
    have hw_u0 : ⟪u 0, w⟫_ℝ = 0 := hw_mem 0
    have hw_ul_zero : ∀ l : ℕ, ⟪u (l + 1), w⟫_ℝ = 0 := fun l ↦ le_antisymm (by
      set q : ℕ := exBlockStart l + (exN l - 1)
      have hmem : ⟪exG u q, w⟫_ℝ ≤ 0 := hw_mem (q + 1); dsimp only [exG] at hmem
      rw [inner_add_left, hw_u0, zero_add, real_inner_smul_left,
        exK_block_add (Nat.sub_lt (exN_pos l) zero_lt_one),
        exJ_block_add (Nat.sub_lt (exN_pos l) zero_lt_one), exWvec_last] at hmem
      exact nonpos_of_mul_nonpos_right hmem (exRho_pos q))
      (ge_of_tendsto' ((innerSL ℝ (u (l + 1))).continuous.continuousAt.tendsto.comp hw_even)
        fun m ↦ (hmain_ind m m le_rfl).2.1 l)
    have hw_zero : w = 0 := inner_self_eq_zero.mp <|
      closure_minimal (fun y hy ↦ Submodule.span_induction (p := fun y _ ↦ ⟪w, y⟫_ℝ = 0)
        (by rintro _ ⟨l, rfl⟩; rw [real_inner_comm]; exact hw_ul_zero l) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_right, h₁, h₂, add_zero])
        (fun _ _ _ hy ↦ by rw [inner_smul_right, hy, mul_zero]) hy)
        (isClosed_singleton.preimage (innerSL ℝ w).continuous)
        (isClosed_closure.mem_of_tendsto hw_even
          (Eventually.of_forall fun m ↦ subset_closure (hmain_ind m m le_rfl).2.2.1))
    have hge_half : (1 / 2 : ℝ) ≤ ‖w‖ ^ 2 :=
      ge_of_tendsto' ((hw_even.norm).pow 2) fun m ↦ (hmain_ind m m le_rfl).2.2.2
    rw [hw_zero, norm_zero] at hge_half; norm_num at hge_half
  obtain ⟨a, ha_mem, hqs⟩ := exFam_exists_quasiSymm_point hu
  refine ⟨fun i ↦ (fun z ↦ z - a) '' exFam u i, u 1 - a, fun n ↦ x n - a, α,
    fun i ↦ ⟨isClosed_image_sub_ex (exFam_closed_convex u i).1 a,
      convex_image_sub_ex (exFam_closed_convex u i).2 a⟩,
    Set.mem_iInter.mpr fun i ↦ ⟨a, Set.mem_iInter.mp ha_mem i, sub_self a⟩,
    fun i ↦ isQuasiSymmetricAt_iff.mp (hqs i), hasAttainedMaxDist_iff.mpr fun y ↦ ?_,
    hrem0.translate (fun i ↦ (exFam_closed_convex u i).1) (fun i ↦ (exFam_closed_convex u i).2)
      (fun i ↦ ⟨0, Set.mem_iInter.mp (exFam_zero_mem u) i⟩) a,
    fun ⟨w, hw⟩ ↦ hx_not_conv ⟨w + a, (hw.add_const a).congr fun n ↦ by abel⟩⟩
  obtain ⟨β, hβ⟩ := hasAttainedMaxDist_iff.mp hatt (y + a)
  have hshift : ∀ j, Metric.infDist y ((fun z ↦ z - a) '' exFam u j) =
      Metric.infDist (y + a) (exFam u j) := fun j ↦ by
    simpa only [add_sub_cancel_right] using infDist_image_sub (exFam u j) a (y + a)
  exact ⟨β, by simp only [hshift, hβ]⟩

end Papers.arxiv_2312_17574
end
end
