module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2303_00147.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial Logarithm Bounds, Planar Convex Hulls, and Visible-Vertex Paths

Establishes:
* Lemma `lem:log-binom` (`log_choose_theta`) and auxiliary entropy/binomial estimates.
* Planar orientation, collinearity, convex-hull compactness (`isCompact_convexHull_finset`),
  extreme-point, and supporting-line lemmas on `EuclideanSpace ℝ (Fin 2)`.
* Observation `obs:visible` (`exists_isVisibleVertex`,
  `exists_two_isVisibleVertex_of_not_collinear`).
* Lemma `lem:vvpath` (`IsVisibleVertexPath.isNoncrossingPathSeq`,
  `IsMaximalVisibleVertexPath.isHamiltonianPathSeq`, `IsVisibleVertexPath.exists_extend`,
  `IsVisibleVertexPath.exists_extend_to_maximal`).
* Lemma `lem:2hull` (`exists_hamiltonianPath_endpoints_of_mem_hullVertices`).
* Lemma `lem:count-vv` (`three_mul_two_pow_offline_le_two_mul_numNoncrossingHamPaths`).
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-! ### 1. Binomial Logarithm Bounds (Lemma `lem:log-binom`) -/

/-- Lower bound `(n / k)^k ≤ n.choose k` for `1 ≤ k ≤ n`. -/
theorem div_pow_le_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) / k) ^ k ≤ (Nat.choose n k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hfact_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_pow, div_le_iff₀ (pow_pos hk_pos k)]
  suffices h : (n : ℝ) ^ k * (k.factorial : ℝ) ≤
      (Nat.choose n k : ℝ) * (k.factorial : ℝ) * (k : ℝ) ^ k by
    nlinarith
  have hdesc : (Nat.choose n k : ℝ) * (k.factorial : ℝ) = (Nat.descFactorial n k : ℝ) := by
    have hnat : n.descFactorial k = k.factorial * n.choose k :=
      Nat.descFactorial_eq_factorial_mul_choose n k
    exact_mod_cast (mul_comm (n.choose k) k.factorial).trans hnat.symm
  rw [hdesc]
  have hprod_desc : (Nat.descFactorial n k : ℝ) = ∏ i ∈ Finset.range k, ((n : ℝ) - i) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    exact Nat.cast_sub (le_trans (le_of_lt hik) hkn)
  have hprod_fact : (k.factorial : ℝ) = ∏ i ∈ Finset.range k, ((k : ℝ) - i) := by
    have h1 : k.factorial = Nat.descFactorial k k := (Nat.descFactorial_self k).symm
    rw [h1, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    exact Nat.cast_sub (le_of_lt (Finset.mem_range.mp hi))
  rw [hprod_desc, hprod_fact]
  have hnk_pow : (n : ℝ) ^ k = ∏ _i ∈ Finset.range k, (n : ℝ) := by simp
  have hkk_pow : (k : ℝ) ^ k = ∏ _i ∈ Finset.range k, (k : ℝ) := by simp
  rw [hnk_pow, hkk_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · have hik : (i : ℝ) ≤ k := by exact_mod_cast le_of_lt (Finset.mem_range.mp hi)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  · have hik : (i : ℝ) ≤ k := by exact_mod_cast le_of_lt (Finset.mem_range.mp hi)
    have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith

/-- Upper bound `n.choose k ≤ (e * n / k)^k` for `1 ≤ k`. -/
theorem choose_le_exp_div_pow {n k : ℕ} (hk : 1 ≤ k) :
    (Nat.choose n k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / k) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hfact_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc_le : (Nat.choose n k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
    have h1 : Nat.choose n k * k.factorial = Nat.descFactorial n k :=
      (mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    have h2 : Nat.descFactorial n k ≤ n ^ k := Nat.descFactorial_le_pow n k
    exact_mod_cast h1.le.trans h2
  have hexp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hexp_eq : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_eq] at hexp
  have hmul : (Nat.choose n k : ℝ) * (k : ℝ) ^ k ≤ Real.exp 1 ^ k * (n : ℝ) ^ k := by
    have h1 : (Nat.choose n k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) :=
      (le_div_iff₀ hfact_pos).mpr hdesc_le
    calc
      (Nat.choose n k : ℝ) * (k : ℝ) ^ k
          ≤ ((n : ℝ) ^ k / (k.factorial : ℝ)) * (k : ℝ) ^ k := by gcongr
      _ = (n : ℝ) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by ring
      _ ≤ (n : ℝ) ^ k * Real.exp 1 ^ k := by gcongr
      _ = Real.exp 1 ^ k * (n : ℝ) ^ k := by ring
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hk_pos k)]
  exact hmul

/-- **Lemma `lem:log-binom`** (Section 3, L194–204): for all integers `k` and `n` with `2 * k ≤ n`,
`log (n.choose k)` is within explicit universal constant factors (`1` and `1 + 1 / log 2`) of
`k * log (n / k)`. -/
theorem log_choose_theta {n k : ℕ} (hk : 2 * k ≤ n) :
    (k : ℝ) * Real.log ((n : ℝ) / k) ≤ Real.log (Nat.choose n k : ℝ) ∧
    Real.log (Nat.choose n k : ℝ) ≤ (1 + 1 / Real.log 2) * ((k : ℝ) * Real.log ((n : ℝ) / k)) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hkn : k ≤ n := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hdiv_ge2 : (2 : ℝ) ≤ (n : ℝ) / k := by
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast hk
  have hdiv_pos : (0 : ℝ) < (n : ℝ) / k := by linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log ((n : ℝ) / k) := Real.log_le_log (by norm_num) hdiv_ge2
  have hchoose_pos : (0 : ℝ) < (Nat.choose n k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hkn)
  constructor
  · have hlb := div_pow_le_choose hk1 hkn
    have hlog := Real.log_le_log (pow_pos hdiv_pos k) hlb
    rwa [Real.log_pow] at hlog
  · have hub := choose_le_exp_div_pow (n := n) hk1
    have hlog := Real.log_le_log hchoose_pos hub
    rw [Real.log_pow, mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' hdiv_pos.ne',
      Real.log_exp] at hlog
    have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log ((n : ℝ) / k) := by
      rw [one_div, inv_mul_eq_div, one_le_div hlog2_pos]
      exact hlog_ge
    nlinarith

/-- Elementary upper bound `m * (log (n / m) + 1) ≤ n` for all `m ≤ n`. -/
theorem mul_log_div_add_one_le {n m : ℕ} (hm : m ≤ n) :
    (m : ℝ) * (Real.log ((n : ℝ) / m) + 1) ≤ n := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have hlog : Real.log ((n : ℝ) / m) ≤ (n : ℝ) / m - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (Nat.cast_pos.mpr (by omega)) hm_pos)
  have h1 : (m : ℝ) * (Real.log ((n : ℝ) / m) + 1) ≤ (m : ℝ) * ((n : ℝ) / m) := by
    have : Real.log ((n : ℝ) / m) + 1 ≤ (n : ℝ) / m := by linarith
    exact mul_le_mul_of_nonneg_left this hm_pos.le
  rwa [mul_div_cancel₀ _ hm_pos.ne'] at h1

/-- Elementary binomial log upper bound `log (n.choose k) ≤ k * (log (n / k) + 1)` for `k ≤ n`. -/
theorem log_choose_le_mul_log_div_add_one {n k : ℕ} (hkn : k ≤ n) :
    Real.log (Nat.choose n k : ℝ) ≤ (k : ℝ) * (Real.log ((n : ℝ) / k) + 1) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hdiv_pos : (0 : ℝ) < (n : ℝ) / k := div_pos hn_pos hk_pos
  have hchoose_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hub := choose_le_exp_div_pow (n := n) hk1
  have hlog := Real.log_le_log hchoose_pos hub
  rw [Real.log_pow, mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' hdiv_pos.ne',
    Real.log_exp] at hlog
  linarith

/-! ### 2. Planar Coordinates, Collinearity, Half-Planes, and Extreme Points -/

/-- Coordinate extensionality in `EuclideanSpace ℝ (Fin 2)`. -/
theorem eq_of_coord_eq {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Endpoints of a nondegenerate open segment do not lie in the open segment. -/
theorem left_notMem_openSegment_of_ne {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    a ∉ openSegment ℝ a b := by
  rintro ⟨t₁, t₂, _, ht₂, hsum, heq⟩
  apply hab
  have h0 : t₂ • (b - a) = 0 := by
    calc
      t₂ • (b - a) = (t₁ • a + t₂ • b) - (t₁ + t₂) • a := by
        rw [add_smul, smul_sub]; abel
      _ = a - a := by rw [heq, hsum, one_smul]
      _ = 0 := sub_self a
  have hba : b - a = 0 := (smul_eq_zero.mp h0).resolve_left ht₂.ne'
  exact (sub_eq_zero.mp hba).symm

/-- Right endpoint of a nondegenerate open segment does not lie in the open segment. -/
theorem right_notMem_openSegment_of_ne {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    b ∉ openSegment ℝ a b := by
  rw [openSegment_symm]
  exact left_notMem_openSegment_of_ne hab.symm

/-- Any subsingleton set is collinear. -/
theorem collinear_of_subsingleton {T : Set (EuclideanSpace ℝ (Fin 2))} (h : T.Subsingleton) :
    Collinear ℝ T := by
  rcases h.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · exact collinear_empty ℝ _
  · exact collinear_singleton ℝ x

/-- If `T` is collinear, then its convex hull is also collinear. -/
theorem collinear_convexHull_of_collinear {T : Set (EuclideanSpace ℝ (Fin 2))}
    (h : Collinear ℝ T) : Collinear ℝ (convexHull ℝ T) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
  rcases h with ⟨p₀, v, hv⟩
  refine ⟨p₀, v, fun x hx ↦ ?_⟩
  let L : Set (EuclideanSpace ℝ (Fin 2)) := {y | ∃ r : ℝ, y = r • v +ᵥ p₀}
  have hL_conv : Convex ℝ L := by
    rintro y₁ ⟨r₁, rfl⟩ y₂ ⟨r₂, rfl⟩ a b ha hb hab
    refine ⟨a * r₁ + b * r₂, ?_⟩
    simp only [vadd_eq_add, smul_add, smul_smul, add_smul]
    calc
      (a * r₁) • v + a • p₀ + ((b * r₂) • v + b • p₀)
          = (a * r₁) • v + (b * r₂) • v + (a + b) • p₀ := by rw [add_smul]; abel
      _ = (a * r₁) • v + (b * r₂) • v + p₀ := by rw [hab, one_smul]
  exact convexHull_min (fun y hy ↦ hv y hy) hL_conv hx

private lemma exists_line_param_of_orient2D_zero {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hor : orient2D a b c = 0) :
    ∃ r : ℝ, c = r • (b - a) +ᵥ a := by
  rw [orient2D_eq] at hor
  by_cases h0 : b 0 - a 0 ≠ 0
  · refine ⟨(c 0 - a 0) / (b 0 - a 0), eq_of_coord_eq ?_ ?_⟩
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [h0]; ring
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [h0]; linarith
  · push Not at h0
    have h1 : b 1 - a 1 ≠ 0 := by
      intro h1
      exact hab (eq_of_coord_eq (by linarith) (by linarith))
    have hc0 : c 0 - a 0 = 0 := by
      have hmul : (b 1 - a 1) * (c 0 - a 0) = 0 := by
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at hor
        exact hor
      exact (mul_eq_zero.mp hmul).resolve_left h1
    refine ⟨(c 1 - a 1) / (b 1 - a 1), eq_of_coord_eq ?_ ?_⟩
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [h0, mul_zero, zero_add]
      linarith
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [h1]; ring

/-- Three points in `EuclideanSpace ℝ (Fin 2)` are collinear iff `orient2D a b c = 0`. -/
theorem collinear_triple_iff_orient2D_eq_zero (a b c : EuclideanSpace ℝ (Fin 2)) :
    Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ↔ orient2D a b c = 0 := by
  constructor
  · intro hcol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    rcases hcol with ⟨p₀, v, hv⟩
    obtain ⟨ra, hra⟩ := hv a (by simp)
    obtain ⟨rb, hrb⟩ := hv b (by simp)
    obtain ⟨rc, hrc⟩ := hv c (by simp)
    rw [orient2D_eq]
    have ha0 : a 0 = ra * v 0 + p₀ 0 := by simpa [vadd_eq_add] using congrArg (· 0) hra
    have ha1 : a 1 = ra * v 1 + p₀ 1 := by simpa [vadd_eq_add] using congrArg (· 1) hra
    have hb0 : b 0 = rb * v 0 + p₀ 0 := by simpa [vadd_eq_add] using congrArg (· 0) hrb
    have hb1 : b 1 = rb * v 1 + p₀ 1 := by simpa [vadd_eq_add] using congrArg (· 1) hrb
    have hc0 : c 0 = rc * v 0 + p₀ 0 := by simpa [vadd_eq_add] using congrArg (· 0) hrc
    have hc1 : c 1 = rc * v 1 + p₀ 1 := by simpa [vadd_eq_add] using congrArg (· 1) hrc
    rw [ha0, ha1, hb0, hb1, hc0, hc1]
    ring
  · intro hor
    by_cases hab : a = b
    · subst hab
      have heq : ({a, a, c} : Set (EuclideanSpace ℝ (Fin 2))) = {a, c} := by ext; simp
      rw [heq]
      exact collinear_pair ℝ a c
    · rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨a, b - a, fun p hp ↦ ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp [vadd_eq_add]⟩
      · exact ⟨1, by simp [vadd_eq_add]⟩
      · exact exists_line_param_of_orient2D_zero hab hor

/-- A planar set `T` is collinear iff every triple in `T` has `orient2D = 0`. -/
theorem collinear_iff_forall_orient2D_eq_zero (T : Set (EuclideanSpace ℝ (Fin 2))) :
    Collinear ℝ T ↔ ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, orient2D a b c = 0 := by
  constructor
  · intro hcol a ha b hb c hc
    rw [← collinear_triple_iff_orient2D_eq_zero]
    exact hcol.subset (by
      intro x hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption)
  · intro h
    by_cases hsub : T.Subsingleton
    · exact collinear_of_subsingleton hsub
    · rw [Set.not_subsingleton_iff] at hsub
      rcases hsub with ⟨a, ha, b, hb, hab⟩
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      exact ⟨a, b - a, fun c hc ↦ exists_line_param_of_orient2D_zero hab (h a ha b hb c hc)⟩

/-- The convex hull of a finite planar point set is compact (and hence closed). -/
theorem isCompact_convexHull_finset (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsCompact (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
  S.finite_toSet.isCompact_convexHull ℝ

/-- Krein–Milman for finite planar sets: `convexHull ℝ (hullVertices S) = convexHull ℝ S`. -/
theorem convexHull_hullVertices_eq (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    convexHull ℝ (hullVertices S : Set (EuclideanSpace ℝ (Fin 2))) =
      convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hcomp := isCompact_convexHull_finset S
  have hkm := closure_convexHull_extremePoints hcomp (convex_convexHull ℝ _)
  rw [extremePoints_convexHull_eq_hullVertices] at hkm
  have hclosed : IsClosed (convexHull ℝ (hullVertices S : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (isCompact_convexHull_finset (hullVertices S)).isClosed
  rwa [hclosed.closure_eq] at hkm

/-- Every nonempty finite planar point set has at least one convex hull vertex. -/
theorem hullVertices_nonempty_of_nonempty {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Nonempty) : (hullVertices S).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hch := convexHull_hullVertices_eq S
  rw [hempty, Finset.coe_empty, convexHull_empty] at hch
  rcases hS with ⟨p, hp⟩
  have hmem : p ∈ (∅ : Set (EuclideanSpace ℝ (Fin 2))) :=
    hch.symm ▸ subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) (Finset.mem_coe.mpr hp)
  exact hmem

/-- If `v ∈ hullVertices S`, then `v` does not lie in the convex hull of `S \ {v}`. -/
theorem notMem_convexHull_erase_of_mem_hullVertices {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ hullVertices S) :
    v ∉ convexHull ℝ ((by classical exact S.erase v : Finset (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  intro hmem
  have hvext : v ∈ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))).extremePoints ℝ :=
    (mem_hullVertices_iff.mp hv).2
  rw [convexHull_eq] at hmem
  rcases hmem with ⟨ι, t, w, z, hw0, hw1, hz, hsum⟩
  by_cases hcard : ∃ i ∈ t, 0 < w i ∧ z i ≠ v
  · obtain ⟨i₀, hi₀, hw₀_pos, hzi₀_ne⟩ := hcard
    have hw₀_lt1 : w i₀ < 1 := by
      by_contra hge
      push Not at hge
      have h1 : w i₀ = 1 := le_antisymm (by
        have := Finset.single_le_sum (fun j hj ↦ hw0 j hj) hi₀; linarith) hge
      have hrest : ∀ j ∈ t, j ≠ i₀ → w j = 0 := by
        intro j hj hne
        have hsum_pair : w i₀ + w j ≤ ∑ k ∈ t, w k := by
          have hsub : ({i₀, j} : Finset ι) ⊆ t := by
            intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> assumption
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ ↦ hw0 k hk)
          rwa [Finset.sum_pair hne.symm] at hle
        linarith [hw0 j hj]
      have heq : t.centerMass w z = z i₀ := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
        rw [Finset.sum_eq_single i₀ (fun j hj hne ↦ by rw [hrest j hj hne, zero_smul])
          (fun h ↦ absurd hi₀ h), h1, one_smul]
      exact hzi₀_ne (heq.symm.trans hsum)
    let w' : ι → ℝ := fun j ↦ if j = i₀ then 0 else w j / (1 - w i₀)
    have h1sub : 0 < 1 - w i₀ := sub_pos.mpr hw₀_lt1
    have hw'sum : ∑ j ∈ t, w' j = 1 := by
      have hsum_er : ∑ j ∈ t, w' j = (∑ j ∈ t.erase i₀, w j) / (1 - w i₀) := by
        rw [Finset.sum_div, ← Finset.add_sum_erase t w' hi₀]
        simp only [w', ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [(Finset.mem_erase.mp hj).1]
      rw [hsum_er, Finset.sum_erase_eq_sub hi₀, hw1, div_self h1sub.ne']
    let y : EuclideanSpace ℝ (Fin 2) := t.centerMass w' z
    have hy_mem : y ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [convexHull_eq]
      refine ⟨ι, t, w', z, ?_, hw'sum, fun j hj ↦ ?_, rfl⟩
      · intro j hj
        dsimp only [w']
        split_ifs
        · exact le_refl 0
        · exact div_nonneg (hw0 j hj) h1sub.le
      · have hje : z j ∈ S.erase v := Finset.mem_coe.mp (hz j hj)
        exact Finset.mem_coe.mpr (Finset.mem_of_mem_erase hje)
    have hzi₀_mem : z i₀ ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
      have hje : z i₀ ∈ S.erase v := Finset.mem_coe.mp (hz i₀ hi₀)
      exact subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
        (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hje))
    have hv_open : v ∈ openSegment ℝ (z i₀) y := by
      refine ⟨w i₀, 1 - w i₀, hw₀_pos, h1sub, by ring, ?_⟩
      have hcm_y : y = ∑ j ∈ t.erase i₀, (w j / (1 - w i₀)) • z j := by
        dsimp only [y]
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw'sum, ← Finset.add_sum_erase _ _ hi₀]
        simp only [w', ↓reduceIte, zero_smul, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [(Finset.mem_erase.mp hj).1]
      rw [hcm_y, Finset.smul_sum]
      have hsimp : ∑ x ∈ t.erase i₀, (1 - w i₀) • (w x / (1 - w i₀)) • z x =
          ∑ x ∈ t.erase i₀, w x • z x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [smul_smul, mul_div_cancel₀ _ h1sub.ne']
      rw [hsimp, Finset.add_sum_erase t (fun j ↦ w j • z j) hi₀]
      rw [← Finset.centerMass_eq_of_sum_1 _ _ hw1]
      exact hsum
    exact hzi₀_ne (hvext.2 hzi₀_mem hy_mem hv_open)
  · push Not at hcard
    have hzero : ∑ i ∈ t, w i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hmem_e : z i ∈ S.erase v := Finset.mem_coe.mp (hz i hi)
      have hne : z i ≠ v := (Finset.mem_erase.mp hmem_e).1
      have hle : w i ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact hne (hcard i hi hpos)
      exact le_antisymm hle (hw0 i hi)
    linarith

/-- A convex hull vertex of `S` that lies in a subset `T ⊆ S` is also a convex hull vertex
of `T`. -/
theorem mem_hullVertices_of_subset {T S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hTS : T ⊆ S) {v : EuclideanSpace ℝ (Fin 2)} (hvT : v ∈ T) (hvS : v ∈ hullVertices S) :
    v ∈ hullVertices T := by
  rw [mem_hullVertices_iff] at hvS ⊢
  refine ⟨hvT, subset_convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) (Finset.mem_coe.mpr hvT),
    ?_⟩
  intro x hx y hy hv_open
  have hmono : convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    convexHull_mono (Finset.coe_subset.mpr hTS)
  exact hvS.2.2 (hmono hx) (hmono hy) hv_open

/-- A non-collinear finite planar point set has at least three convex hull vertices. -/
theorem three_le_card_hullVertices_of_not_collinear {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    3 ≤ (hullVertices S).card := by
  by_contra hlt
  push Not at hlt
  have hcol_hv : Collinear ℝ (hullVertices S : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hcard : (hullVertices S).card ≤ 2 := Nat.lt_succ_iff.mp hlt
    rcases Nat.le_iff_lt_or_eq.mp hcard with hlt2 | heq2
    · have hcard1 : (hullVertices S).card ≤ 1 := Nat.lt_succ_iff.mp hlt2
      exact collinear_of_subsingleton (Finset.card_le_one.mp hcard1)
    · obtain ⟨a, b, _, heq⟩ := Finset.card_eq_two.mp heq2
      rw [heq, Finset.coe_pair]
      exact collinear_pair ℝ a b
  have hcol_ch : Collinear ℝ (convexHull ℝ (hullVertices S : Set (EuclideanSpace ℝ (Fin 2)))) :=
    collinear_convexHull_of_collinear hcol_hv
  rw [convexHull_hullVertices_eq] at hcol_ch
  exact hnc (hcol_ch.subset (subset_convexHull ℝ _))

/-- Separating a convex hull vertex from the remaining points by a linear functional. -/
theorem exists_strict_linear_sep_of_mem_hullVertices {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ hullVertices S) :
    ∃ f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ, ∀ q ∈ S, q ≠ v → f q < f v := by
  classical
  have hnot := notMem_convexHull_erase_of_mem_hullVertices hv
  have hcomp := isCompact_convexHull_finset (S.erase v)
  obtain ⟨f, u, hfv, hfb⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcomp.isClosed hnot
  refine ⟨(-f).toLinearMap, fun q hq hne ↦ ?_⟩
  have hq_mem : q ∈ convexHull ℝ ((S.erase v : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hq⟩))
  have hlt := hfb q hq_mem
  change -f q < -f v
  linarith

/-! ### 3. Visible Vertices (Observation `obs:visible`) -/

/-- Helper: given `S.Nonempty` and `p ∉ convexHull ℝ S`, constructs both the minimum-slope and
maximum-slope visible vertices of `S` from `p`. -/
private lemma exists_extreme_visible_vertices {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Nonempty) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∉ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ (f g : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (qmin qmax : EuclideanSpace ℝ (Fin 2)),
      (∀ q ∈ S, 0 < f (q - p)) ∧
      IsVisibleVertex S p qmin ∧
      IsVisibleVertex S p qmax ∧
      (∀ q ∈ S, g (qmin - p) / f (qmin - p) ≤ g (q - p) / f (q - p)) ∧
      (∀ q ∈ S, g (q - p) / f (q - p) ≤ g (qmax - p) / f (qmax - p)) ∧
      (¬ Collinear ℝ (insert p (S : Set (EuclideanSpace ℝ (Fin 2)))) → qmin ≠ qmax) := by
  classical
  have hcomp := isCompact_convexHull_finset S
  obtain ⟨L, u, hLp, hLb⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcomp.isClosed hp
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := L.toLinearMap
  have hf_pos : ∀ q ∈ S, 0 < f (q - p) := by
    intro q hq
    have hq_ch : q ∈ convexHull ℝ (S : Set _) := subset_convexHull ℝ _ (Finset.mem_coe.mpr hq)
    have h1 := hLb q hq_ch
    change 0 < L (q - p)
    rw [map_sub]
    linarith
  let e0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let a : ℝ := f e0
  let b : ℝ := f e1
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    obtain ⟨q₀, hq₀⟩ := hS
    have hpos := hf_pos q₀ hq₀
    by_contra hzero
    push Not at hzero
    have hq_eq : q₀ - p = ((q₀ - p) 0) • e0 + ((q₀ - p) 1) • e1 :=
      eq_of_coord_eq (by simp [e0, e1]) (by simp [e0, e1])
    have hfz : f (q₀ - p) = 0 := by
      rw [hq_eq, map_add, map_smul, map_smul]
      simp [a, b, hzero.1, hzero.2]
    linarith
  let g : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ -b * x 0 + a * x 1
      map_add' := fun x y ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun c x ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hf_formula : ∀ x : EuclideanSpace ℝ (Fin 2), f x = a * x 0 + b * x 1 := by
    intro x
    have hx : x = (x 0) • e0 + (x 1) • e1 :=
      eq_of_coord_eq (by simp [e0, e1]) (by simp [e0, e1])
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [a, b, mul_comm]
  let slope : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ g (q - p) / f (q - p)
  obtain ⟨q₀_min, hq₀_min, hmin_slope⟩ := S.exists_min_image slope hS
  let Smin := S.filter (fun q ↦ slope q = slope q₀_min)
  have hSmin_ne : Smin.Nonempty := ⟨q₀_min, Finset.mem_filter.mpr ⟨hq₀_min, rfl⟩⟩
  obtain ⟨qmin, hqmin_f, hqmin_dist⟩ := Smin.exists_min_image (fun q ↦ f (q - p)) hSmin_ne
  have hqmin_S : qmin ∈ S := (Finset.mem_filter.mp hqmin_f).1
  have hqmin_sl : slope qmin = slope q₀_min := (Finset.mem_filter.mp hqmin_f).2
  obtain ⟨q₀_max, hq₀_max, hmax_slope⟩ := S.exists_max_image slope hS
  let Smax := S.filter (fun q ↦ slope q = slope q₀_max)
  have hSmax_ne : Smax.Nonempty := ⟨q₀_max, Finset.mem_filter.mpr ⟨hq₀_max, rfl⟩⟩
  obtain ⟨qmax, hqmax_f, hqmax_dist⟩ := Smax.exists_min_image (fun q ↦ f (q - p)) hSmax_ne
  have hqmax_S : qmax ∈ S := (Finset.mem_filter.mp hqmax_f).1
  have hqmax_sl : slope qmax = slope q₀_max := (Finset.mem_filter.mp hqmax_f).2
  have hvis_of_min : ∀ (g' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
      (qstar : EuclideanSpace ℝ (Fin 2)),
      qstar ∈ S →
      (∀ q ∈ S, g' (qstar - p) / f (qstar - p) ≤ g' (q - p) / f (q - p)) →
      (∀ q ∈ S, g' (q - p) / f (q - p) = g' (qstar - p) / f (qstar - p) →
        f (qstar - p) ≤ f (q - p)) →
      (∀ x : EuclideanSpace ℝ (Fin 2), f x = 0 → g' x = 0 → x = 0) →
      IsVisibleVertex S p qstar := by
    intro g' qstar hqstar hsl hdist hker
    let s0 := g' (qstar - p) / f (qstar - p)
    let ψ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := g' - s0 • f
    have hψ_nonneg : ∀ q ∈ S, 0 ≤ ψ (q - p) := by
      intro q hq
      have hfp := hf_pos q hq
      have hs := hsl q hq
      change 0 ≤ g' (q - p) - s0 * f (q - p)
      rw [le_div_iff₀ hfp] at hs
      linarith
    have hψ_qstar : ψ (qstar - p) = 0 := by
      change g' (qstar - p) - (g' (qstar - p) / f (qstar - p)) * f (qstar - p) = 0
      rw [div_mul_cancel₀ _ (hf_pos qstar hqstar).ne', sub_self]
    have hψ_ch : ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))),
        0 ≤ ψ (x - p) ∧ (ψ (x - p) = 0 → f (qstar - p) ≤ f (x - p)) := by
      intro x hx
      rw [convexHull_eq] at hx
      rcases hx with ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩
      have hcm_sub : t.centerMass w z - p = ∑ i ∈ t, w i • (z i - p) := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
        have hp_eq : p = ∑ i ∈ t, w i • p := by rw [← Finset.sum_smul, hw1, one_smul]
        conv_lhs => rw [hp_eq]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ (smul_sub (w i) (z i) p).symm
      have hψ_sum : ψ (t.centerMass w z - p) = ∑ i ∈ t, w i * ψ (z i - p) := by
        rw [hcm_sub, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      refine ⟨?_, ?_⟩
      · rw [hψ_sum]
        exact Finset.sum_nonneg fun i hi ↦
          mul_nonneg (hw0 i hi) (hψ_nonneg (z i) (Finset.mem_coe.mp (hz i hi)))
      · intro hzero
        rw [hψ_sum] at hzero
        have hall : ∀ i ∈ t, w i * ψ (z i - p) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
            mul_nonneg (hw0 i hi) (hψ_nonneg (z i) (Finset.mem_coe.mp (hz i hi)))).mp hzero
        have hf_sum : f (t.centerMass w z - p) = ∑ i ∈ t, w i * f (z i - p) := by
          rw [hcm_sub, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
        rw [hf_sum]
        calc
          f (qstar - p) = ∑ i ∈ t, w i * f (qstar - p) := by rw [← Finset.sum_mul, hw1, one_mul]
          _ ≤ ∑ i ∈ t, w i * f (z i - p) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            by_cases hwi : w i = 0
            · simp [hwi]
            · have hψi : ψ (z i - p) = 0 := (mul_eq_zero.mp (hall i hi)).resolve_left hwi
              have hzi : z i ∈ S := Finset.mem_coe.mp (hz i hi)
              have hs_eq : g' (z i - p) / f (z i - p) = s0 := by
                have hfp := hf_pos (z i) hzi
                rw [div_eq_iff hfp.ne']
                change g' (z i - p) - s0 * f (z i - p) = 0 at hψi
                linarith
              exact mul_le_mul_of_nonneg_left (hdist (z i) hzi hs_eq) (hw0 i hi)
    rw [isVisibleVertex_iff]
    refine ⟨hp, ?_, ?_⟩
    · rw [mem_hullVertices_iff]
      refine ⟨hqstar, subset_convexHull ℝ _ (Finset.mem_coe.mpr hqstar), ?_⟩
      intro x hx y hy hq_open
      rcases hq_open with ⟨tx, ty, htx, hty, hsum1, hcomb⟩
      have hcomb_sub : qstar - p = tx • (x - p) + ty • (y - p) := by
        calc
          qstar - p = (tx • x + ty • y) - (tx + ty) • p := by rw [hcomb, hsum1, one_smul]
          _ = tx • (x - p) + ty • (y - p) := by rw [add_smul, smul_sub, smul_sub]; abel
      have hψ_eq : tx * ψ (x - p) + ty * ψ (y - p) = 0 := by
        have := congrArg ψ hcomb_sub
        rw [hψ_qstar, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
        exact this.symm
      have hψx : ψ (x - p) = 0 := by nlinarith [(hψ_ch x hx).1, (hψ_ch y hy).1]
      have hψy : ψ (y - p) = 0 := by nlinarith [(hψ_ch x hx).1, (hψ_ch y hy).1]
      have hfx_ge := (hψ_ch x hx).2 hψx
      have hfy_ge := (hψ_ch y hy).2 hψy
      have hf_comb : tx * f (x - p) + ty * f (y - p) = f (qstar - p) := by
        have := congrArg f hcomb_sub
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
        exact this.symm
      have hf_id : tx * f (qstar - p) + ty * f (qstar - p) = f (qstar - p) := by
        rw [← add_mul, hsum1, one_mul]
      have hfx_eq : f (x - p) = f (qstar - p) := by
        nlinarith [mul_le_mul_of_nonneg_left hfx_ge htx.le,
          mul_le_mul_of_nonneg_left hfy_ge hty.le]
      have hf0 : f (x - qstar) = 0 := by
        have : x - qstar = (x - p) - (qstar - p) := by abel
        rw [this, map_sub, hfx_eq, sub_self]
      have hg0 : g' (x - qstar) = 0 := by
        have h1 : ψ (x - qstar) = 0 := by
          have : x - qstar = (x - p) - (qstar - p) := by abel
          rw [this, map_sub, hψx, hψ_qstar, sub_self]
        change g' (x - qstar) - s0 * f (x - qstar) = 0 at h1
        rw [hf0, mul_zero, sub_zero] at h1
        exact h1
      exact sub_eq_zero.mp (hker (x - qstar) hf0 hg0)
    · rw [Set.disjoint_left]
      intro y hy_seg hy_ch
      rcases hy_seg with ⟨t1, t2, ht1, ht2, hsum1, hy_eq⟩
      have hy_sub : y - p = t2 • (qstar - p) := by
        calc
          y - p = (t1 • p + t2 • qstar) - (t1 + t2) • p := by rw [← hy_eq, hsum1, one_smul]
          _ = t2 • (qstar - p) := by rw [add_smul, smul_sub]; abel
      have hψy : ψ (y - p) = 0 := by rw [hy_sub, map_smul, hψ_qstar, smul_zero]
      have hfy_ge := (hψ_ch y hy_ch).2 hψy
      have hfy_lt : f (y - p) < f (qstar - p) := by
        rw [hy_sub, map_smul, smul_eq_mul]
        nlinarith [hf_pos qstar hqstar]
      linarith
  have hker_g : ∀ x : EuclideanSpace ℝ (Fin 2), f x = 0 → g x = 0 → x = 0 := by
    intro x hfx hgx
    rw [hf_formula] at hfx
    change -b * x 0 + a * x 1 = 0 at hgx
    have hdet : 0 < a * a + b * b := by
      rcases hab_ne with ha | hb
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr ha) (mul_self_nonneg b)
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg a) (mul_self_pos.mpr hb)
    have hx0 : x 0 = 0 := by
      have : (a * a + b * b) * x 0 = a * (a * x 0 + b * x 1) - b * (-b * x 0 + a * x 1) := by ring
      rw [hfx, hgx] at this
      nlinarith
    have hx1 : x 1 = 0 := by
      have : (a * a + b * b) * x 1 = b * (a * x 0 + b * x 1) + a * (-b * x 0 + a * x 1) := by ring
      rw [hfx, hgx] at this
      nlinarith
    exact eq_of_coord_eq hx0 hx1
  have hker_neg_g : ∀ x : EuclideanSpace ℝ (Fin 2), f x = 0 → (-g) x = 0 → x = 0 := by
    intro x hfx hgx
    exact hker_g x hfx (neg_eq_zero.mp hgx)
  have hmin_q : ∀ q ∈ S, slope qmin ≤ slope q := fun q hq ↦ by
    rw [hqmin_sl]; exact hmin_slope q hq
  have hmax_q : ∀ q ∈ S, slope q ≤ slope qmax := fun q hq ↦ by
    rw [hqmax_sl]; exact hmax_slope q hq
  have hvis_min : IsVisibleVertex S p qmin :=
    hvis_of_min g qmin hqmin_S
      (fun q hq ↦ hmin_q q hq)
      (fun q hq hsl ↦ hqmin_dist q
        (Finset.mem_filter.mpr ⟨hq, hsl.trans hqmin_sl⟩))
      hker_g
  have hvis_max : IsVisibleVertex S p qmax :=
    hvis_of_min (-g) qmax hqmax_S
      (fun q hq ↦ by
        simp only [LinearMap.neg_apply, neg_div, neg_le_neg_iff]
        exact hmax_q q hq)
      (fun q hq hsl ↦ by
        simp only [LinearMap.neg_apply, neg_div, neg_inj] at hsl
        exact hqmax_dist q (Finset.mem_filter.mpr ⟨hq, hsl.trans hqmax_sl⟩))
      hker_neg_g
  refine ⟨f, g, qmin, qmax, hf_pos, hvis_min, hvis_max,
    fun q hq ↦ hmin_q q hq, fun q hq ↦ hmax_q q hq, ?_⟩
  intro hnc heq
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p, qmin - p, fun x hx ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hx with rfl | hxS
  · exact ⟨0, by simp [vadd_eq_add]⟩
  · have hxS' : x ∈ S := Finset.mem_coe.mp hxS
    have hle1 : slope qmin ≤ slope x := hmin_q x hxS'
    have hle2 : slope x ≤ slope qmin := heq ▸ hmax_q x hxS'
    have hsl_eq : slope x = slope qmin := le_antisymm hle2 hle1
    let t : ℝ := f (x - p) / f (qmin - p)
    refine ⟨t, ?_⟩
    have hf_diff : f ((x - p) - t • (qmin - p)) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul]
      dsimp only [t]
      rw [div_mul_cancel₀ _ (hf_pos qmin hqmin_S).ne', sub_self]
    have hg_diff : g ((x - p) - t • (qmin - p)) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul]
      dsimp only [t, slope] at hsl_eq ⊢
      have h1 : g (x - p) = (g (qmin - p) / f (qmin - p)) * f (x - p) := by
        rw [← hsl_eq, div_mul_cancel₀ _ (hf_pos x hxS').ne']
      rw [h1]; ring
    have hdiff0 := hker_g _ hf_diff hg_diff
    rw [sub_eq_zero] at hdiff0
    simpa [vadd_eq_add] using eq_add_of_sub_eq hdiff0

/-- **Observation `obs:visible` (part 1)** (Section 3.2, L242–245): every nonempty finite point
set `S` and point `p ∉ convexHull ℝ S` has at least one visible vertex of `S` from `p`. -/
theorem exists_isVisibleVertex {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : S.Nonempty)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ q, IsVisibleVertex S p q := by
  obtain ⟨_, _, qmin, _, _, hvis, _, _, _, _⟩ := exists_extreme_visible_vertices hS hp
  exact ⟨qmin, hvis⟩

/-- **Observation `obs:visible` (part 2)** (Section 3.2, L242–245): if `S ∪ {p}` is not collinear
and `p ∉ convexHull ℝ S`, there are at least two distinct visible vertices of `S` from `p`. -/
theorem exists_two_isVisibleVertex_of_not_collinear {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Nonempty) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∉ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hnc : ¬ Collinear ℝ (insert p (S : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃ q₁ q₂, q₁ ≠ q₂ ∧ IsVisibleVertex S p q₁ ∧ IsVisibleVertex S p q₂ := by
  obtain ⟨_, _, qmin, qmax, _, hvis1, hvis2, _, _, hne⟩ := exists_extreme_visible_vertices hS hp
  exact ⟨qmin, qmax, hne hnc, hvis1, hvis2⟩

/-! ### 4. Visible-Vertex Paths (Lemmas `lem:vvpath`, `lem:2hull`, `lem:count-vv`) -/

/-- Every vertex in a visible-vertex path of `S` belongs to `S`, and the list has no duplicates. -/
theorem IsVisibleVertexPath.nodup_and_subset {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} (h : IsVisibleVertexPath S l) :
    l.Nodup ∧ ∀ p ∈ l, p ∈ S := by
  classical
  induction l generalizing S with
  | nil => exact ⟨List.nodup_nil, fun _ hp ↦ by simp at hp⟩
  | cons v rest ih =>
    cases rest with
    | nil =>
      rw [isVisibleVertexPath_singleton_iff] at h
      have hvS : v ∈ S := (mem_hullVertices_iff.mp h).1
      exact ⟨List.nodup_singleton v,
        fun p hp ↦ by simp only [List.mem_singleton] at hp; exact hp ▸ hvS⟩
    | cons w tail =>
      rw [isVisibleVertexPath_cons_cons_iff] at h
      rcases h with ⟨hv, _, hrest⟩
      have hvS : v ∈ S := (mem_hullVertices_iff.mp hv).1
      obtain ⟨hnodup, hsub⟩ := ih hrest
      refine ⟨List.nodup_cons.mpr ⟨?_, hnodup⟩, ?_⟩
      · intro hmem
        exact (Finset.mem_erase.mp (hsub v hmem)).1 rfl
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hpt
        · exact hvS
        · exact Finset.mem_of_mem_erase (hsub p hpt)

/-- Helper: in a visible-vertex step, `segment ℝ p q ∩ convexHull ℝ T = {q}`. -/
private lemma segment_inter_convexHull_of_isVisibleVertex {T : Finset (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (h : IsVisibleVertex T p q) :
    segment ℝ p q ∩ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) = {q} := by
  rw [isVisibleVertex_iff] at h
  ext x
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx_seg, hx_ch⟩
    rw [← insert_endpoints_openSegment] at hx_seg
    rcases hx_seg with rfl | rfl | hx_open
    · exact absurd hx_ch h.1
    · rfl
    · exact absurd hx_ch (Set.disjoint_left.mp h.2.2 hx_open)
  · intro hxq
    rw [hxq]
    exact ⟨right_mem_segment ℝ p q,
      subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_hullVertices_iff.mp h.2.1).1)⟩

/-- **Lemma `lem:vvpath` (part 1)** (Section 3.2, L249–258): every visible-vertex path is a
non-crossing path sequence. -/
theorem IsVisibleVertexPath.isNoncrossingPathSeq {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} (h : IsVisibleVertexPath S l) :
    IsNoncrossingPathSeq S l := by
  classical
  induction l generalizing S with
  | nil => exact isNoncrossingPathSeq_nil S
  | cons v rest ih =>
    cases rest with
    | nil =>
      rw [isVisibleVertexPath_singleton_iff] at h
      exact isNoncrossingPathSeq_singleton (mem_hullVertices_iff.mp h).1
    | cons w tail =>
      obtain ⟨hnodup, hmem⟩ := h.nodup_and_subset
      rw [isVisibleVertexPath_cons_cons_iff] at h
      rcases h with ⟨hv, hvis, hrest⟩
      have hnc_rest := isNoncrossingPathSeq_iff.mp (ih hrest)
      have hvw_inter := segment_inter_convexHull_of_isVisibleVertex hvis
      rw [isVisibleVertex_iff] at hvis
      have hv_not_ch : v ∉ convexHull ℝ ((S.erase v : Finset _) : Set _) := hvis.1
      have hrest_sub_er : ∀ x ∈ w :: tail, x ∈ S.erase v := hnc_rest.2.1
      rw [isNoncrossingPathSeq_iff]
      refine ⟨hnodup, hmem, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
          rw [Set.disjoint_left]
          intro x hx_open hx_S
          have hx_S' : x ∈ S := Finset.mem_coe.mp hx_S
          by_cases hxv : x = v
          · rw [hxv] at hx_open
            exact left_notMem_openSegment_of_ne (by
              intro heq
              have hwe : w ∈ S.erase v := (mem_hullVertices_iff.mp hvis.2.1).1
              exact (Finset.mem_erase.mp hwe).1 heq.symm) hx_open
          · have hx_er : x ∈ S.erase v := Finset.mem_erase.mpr ⟨hxv, hx_S'⟩
            exact Set.disjoint_left.mp hvis.2.2 hx_open
              (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx_er))
        | succ i' =>
          have hi' : i' + 1 < (w :: tail).length := by simpa using hi
          rw [Set.disjoint_left]
          intro x hx_open hx_S
          have hx_S' : x ∈ S := Finset.mem_coe.mp hx_S
          by_cases hxv : x = v
          · rw [hxv] at hx_open
            have h1 : (w :: tail)[i'] ∈ convexHull ℝ ((S.erase v : Finset _) : Set _) :=
              subset_convexHull ℝ _ (Finset.mem_coe.mpr (hrest_sub_er _ (List.getElem_mem _)))
            have h2 : (w :: tail)[i' + 1] ∈ convexHull ℝ ((S.erase v : Finset _) : Set _) :=
              subset_convexHull ℝ _ (Finset.mem_coe.mpr (hrest_sub_er _ (List.getElem_mem _)))
            exact hv_not_ch ((convex_convexHull ℝ _).openSegment_subset h1 h2 hx_open)
          · exact Set.disjoint_left.mp (hnc_rest.2.2.1 i' hi') hx_open
              (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxv, hx_S'⟩))
      · intro i j hi hj hij
        have hzero_vs_succ : ∀ (k : ℕ) (hk : k + 1 < (w :: tail).length),
            SegmentsNoncrossing v w (w :: tail)[k] (w :: tail)[k + 1] := by
          intro k hk
          rw [segmentsNoncrossing_iff]
          intro x ⟨hx1, hx2⟩
          have h1 : (w :: tail)[k] ∈ convexHull ℝ ((S.erase v : Finset _) : Set _) :=
            subset_convexHull ℝ _ (Finset.mem_coe.mpr (hrest_sub_er _ (List.getElem_mem _)))
          have h2 : (w :: tail)[k + 1] ∈ convexHull ℝ ((S.erase v : Finset _) : Set _) :=
            subset_convexHull ℝ _ (Finset.mem_coe.mpr (hrest_sub_er _ (List.getElem_mem _)))
          have hx_ch : x ∈ convexHull ℝ ((S.erase v : Finset _) : Set _) :=
            (convex_convexHull ℝ _).segment_subset h1 h2 hx2
          have hxw : x = w := by
            have : x ∈ segment ℝ v w ∩ convexHull ℝ ((S.erase v : Finset _) : Set _) :=
              ⟨hx1, hx_ch⟩
            rw [hvw_inter] at this
            exact this
          rw [hxw] at hx2 ⊢
          cases k with
          | zero => simp
          | succ k' =>
            exfalso
            have hw_hv : w ∈ hullVertices (S.erase v) := hvis.2.1
            have hw_not_ch : w ∉ convexHull ℝ
                (((S.erase v).erase w : Finset _) : Set _) :=
              notMem_convexHull_erase_of_mem_hullVertices hw_hv
            have hnodup_rest : (w :: tail).Nodup := hnc_rest.1
            have hk1_ne : (w :: tail)[k' + 1] ≠ w := by
              intro heq
              have heq' : (w :: tail)[k' + 1] = (w :: tail)[0] := heq
              have hidx := (List.Nodup.getElem_inj_iff hnodup_rest).mp heq'
              omega
            have hk2_ne : (w :: tail)[k' + 2] ≠ w := by
              intro heq
              have heq' : (w :: tail)[k' + 2] = (w :: tail)[0] := heq
              have hidx := (List.Nodup.getElem_inj_iff hnodup_rest).mp heq'
              omega
            have ha_mem : (w :: tail)[k' + 1] ∈
                convexHull ℝ (((S.erase v).erase w : Finset _) : Set _) :=
              subset_convexHull ℝ _ (Finset.mem_coe.mpr
                (Finset.mem_erase.mpr ⟨hk1_ne, hrest_sub_er _ (List.getElem_mem _)⟩))
            have hb_mem : (w :: tail)[k' + 2] ∈
                convexHull ℝ (((S.erase v).erase w : Finset _) : Set _) :=
              subset_convexHull ℝ _ (Finset.mem_coe.mpr
                (Finset.mem_erase.mpr ⟨hk2_ne, hrest_sub_er _ (List.getElem_mem _)⟩))
            exact hw_not_ch ((convex_convexHull ℝ _).segment_subset ha_mem hb_mem hx2)
        cases i with
        | zero =>
          cases j with
          | zero => exact absurd rfl hij
          | succ j' => exact hzero_vs_succ j' (by simpa using hj)
        | succ i' =>
          cases j with
          | zero => exact (hzero_vs_succ i' (by simpa using hi)).symm
          | succ j' =>
            exact hnc_rest.2.2.2 i' j' (by simpa using hi) (by simpa using hj) (by omega)

/-- **Lemma `lem:vvpath` (part 2)** (Section 3.2, L249–258): every maximal visible-vertex path of
a nonempty point set is a non-crossing Hamiltonian path. -/
theorem IsMaximalVisibleVertexPath.isHamiltonianPathSeq {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Nonempty) {l : List (EuclideanSpace ℝ (Fin 2))} (h : IsMaximalVisibleVertexPath S l) :
    IsHamiltonianPathSeq S l := by
  rw [isMaximalVisibleVertexPath_iff] at h
  rw [isHamiltonianPathSeq_iff]
  refine ⟨?_, h.1.isNoncrossingPathSeq, h.2⟩
  intro hnil
  subst hnil
  have hc := h.2
  simp only [List.length_nil] at hc
  exact hS.ne_empty (Finset.card_eq_zero.mp hc.symm)

/-- Appending a visible vertex `q` of the remaining points `S \ l.toFinset` to a visible-vertex
path `l` yields a visible-vertex path. -/
theorem IsVisibleVertexPath.append_visible {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} (hl : IsVisibleVertexPath S l)
    {q : EuclideanSpace ℝ (Fin 2)}
    (hq : match l.getLast? with
      | none => q ∈ hullVertices S
      | some p => IsVisibleVertex (by classical exact S \ l.toFinset) p q) :
    IsVisibleVertexPath S (l ++ [q]) := by
  classical
  induction l generalizing S with
  | nil =>
    rw [List.nil_append, isVisibleVertexPath_singleton_iff]
    simpa using hq
  | cons v rest ih =>
    cases rest with
    | nil =>
      rw [isVisibleVertexPath_singleton_iff] at hl
      simp only [List.getLast?_singleton] at hq
      have hdiff : S \ ({v} : Finset _) = S.erase v := by ext x; simp [and_comm]
      have hq' : IsVisibleVertex (S.erase v) v q := by simpa [hdiff] using hq
      rw [List.cons_append, List.nil_append, isVisibleVertexPath_cons_cons_iff]
      exact ⟨hl, hq', (isVisibleVertexPath_singleton_iff).mpr (isVisibleVertex_iff.mp hq').2.1⟩
    | cons w tail =>
      rw [isVisibleVertexPath_cons_cons_iff] at hl
      rcases hl with ⟨hv, hvis, hrest⟩
      rw [List.cons_append, List.cons_append, isVisibleVertexPath_cons_cons_iff]
      refine ⟨hv, hvis, ih hrest ?_⟩
      simp only [List.getLast?_cons_cons] at hq ⊢
      have hdiff : S.erase v \ (w :: tail).toFinset = S \ (v :: w :: tail).toFinset := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset, List.mem_cons]
        tauto
      rw [hdiff]
      exact hq

/-- Helper: the last vertex of a nonempty visible-vertex path is not in the convex hull of the
remaining unused points. -/
private lemma last_notMem_convexHull_sdiff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} (hl : IsVisibleVertexPath S l)
    {p : EuclideanSpace ℝ (Fin 2)} (hlast : l.getLast? = some p) :
    p ∉ convexHull ℝ ((by classical exact S \ l.toFinset : Finset _) : Set _) := by
  classical
  induction l generalizing S with
  | nil => simp at hlast
  | cons v rest ih =>
    cases rest with
    | nil =>
      rw [isVisibleVertexPath_singleton_iff] at hl
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      have hdiff : S \ ({v} : Finset _) = S.erase v := by ext x; simp [and_comm]
      simpa [hdiff] using notMem_convexHull_erase_of_mem_hullVertices hl
    | cons w tail =>
      rw [isVisibleVertexPath_cons_cons_iff] at hl
      rcases hl with ⟨_, _, hrest⟩
      simp only [List.getLast?_cons_cons] at hlast
      have hdiff : S.erase v \ (w :: tail).toFinset = S \ (v :: w :: tail).toFinset := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset, List.mem_cons]
        tauto
      rw [← hdiff]
      exact ih hrest hlast

/-- **Lemma `lem:vvpath` (part 3)** (Section 3.2, L249–258): every non-maximal visible-vertex path
can be extended by one vertex to a longer visible-vertex path. -/
theorem IsVisibleVertexPath.exists_extend {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} (hl : IsVisibleVertexPath S l)
    (hlt : l.length < S.card) :
    ∃ q : EuclideanSpace ℝ (Fin 2), IsVisibleVertexPath S (l ++ [q]) := by
  classical
  cases hlast : l.getLast? with
  | none =>
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hq⟩ := hullVertices_nonempty_of_nonempty hS
    exact ⟨q, hl.append_visible (by simpa [hlast] using hq)⟩
  | some p =>
    obtain ⟨hnodup, hsub⟩ := hl.nodup_and_subset
    have hrem_ne : (S \ l.toFinset).Nonempty := by
      have hcard_lt : l.toFinset.card < S.card := by
        rwa [List.toFinset_card_of_nodup hnodup]
      exact Finset.sdiff_nonempty.mpr fun h ↦ by
        have := Finset.card_le_card h; omega
    have hp_not_ch := last_notMem_convexHull_sdiff hl hlast
    obtain ⟨q, hq⟩ := exists_isVisibleVertex hrem_ne hp_not_ch
    exact ⟨q, hl.append_visible (by simpa [hlast] using hq)⟩

/-- Every visible-vertex path extends to a maximal visible-vertex path (preserving it as a
prefix). -/
theorem IsVisibleVertexPath.exists_extend_to_maximal {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} (hl : IsVisibleVertexPath S l) :
    ∃ l' : List (EuclideanSpace ℝ (Fin 2)),
      l <+: l' ∧ IsMaximalVisibleVertexPath S l' := by
  classical
  suffices h : ∀ d : ℕ, ∀ l : List (EuclideanSpace ℝ (Fin 2)),
      IsVisibleVertexPath S l → S.card - l.length = d →
      ∃ l', l <+: l' ∧ IsMaximalVisibleVertexPath S l' by
    exact h (S.card - l.length) l hl rfl
  intro d
  induction d with
  | zero =>
    intro l hl hd
    obtain ⟨hn, hs⟩ := hl.nodup_and_subset
    have hle' : l.length ≤ S.card := by
      simpa [List.toFinset_card_of_nodup hn] using
        Finset.card_le_card (fun x hx ↦ hs x (List.mem_toFinset.mp hx))
    exact ⟨l, List.prefix_refl l, isMaximalVisibleVertexPath_iff.mpr ⟨hl, by omega⟩⟩
  | succ d ih =>
    intro l hl hd
    obtain ⟨q, hq⟩ := hl.exists_extend (by omega)
    have hd' : S.card - (l ++ [q]).length = d := by simp; omega
    obtain ⟨l', hpref, hmax⟩ := ih (l ++ [q]) hq hd'
    exact ⟨l', (List.prefix_append l [q]).trans hpref, hmax⟩

/-- **Lemma `lem:2hull`** (Section 3.2, L260–268): in every finite point set `S`, every two
distinct vertices `p` and `q` of the convex hull of `S` form the endpoints of a non-crossing
Hamiltonian path (in fact, a maximal visible-vertex path starting at `p` and ending at `q`). -/
theorem exists_hamiltonianPath_endpoints_of_mem_hullVertices
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ hullVertices S) (hq : q ∈ hullVertices S) (hpq : p ≠ q) :
    ∃ l : List (EuclideanSpace ℝ (Fin 2)),
      IsMaximalVisibleVertexPath S l ∧ l.head? = some p ∧ l.getLast? = some q := by
  classical
  suffices h : ∀ n : ℕ, ∀ (T : Finset (EuclideanSpace ℝ (Fin 2)))
      (u q : EuclideanSpace ℝ (Fin 2)), T.card = n →
      u ∈ hullVertices T → q ∈ hullVertices T → u ≠ q →
      ∃ l : List (EuclideanSpace ℝ (Fin 2)),
        IsMaximalVisibleVertexPath T l ∧ l.head? = some u ∧ l.getLast? = some q by
    exact h S.card S p q rfl hp hq hpq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T u q hcard hu hq huq
    have huT : u ∈ T := (mem_hullVertices_iff.mp hu).1
    have hqT : q ∈ T := (mem_hullVertices_iff.mp hq).1
    let R := T.erase u
    have hR_card : R.card = n - 1 := by rw [Finset.card_erase_of_mem huT, hcard]
    have hqR : q ∈ R := Finset.mem_erase.mpr ⟨huq.symm, hqT⟩
    have hq_hvR : q ∈ hullVertices R := mem_hullVertices_of_subset (Finset.erase_subset u T) hqR hq
    have hu_not_chR : u ∉ convexHull ℝ (R : Set (EuclideanSpace ℝ (Fin 2))) :=
      notMem_convexHull_erase_of_mem_hullVertices hu
    by_cases hR1 : R.card = 1
    · have hR_eq : R = {q} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hqR, fun x hx ↦ by
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hR1
        rw [hy] at hqR hx
        simp only [Finset.mem_singleton] at hqR hx
        exact hx.trans hqR.symm⟩
      have hvis : IsVisibleVertex R u q := by
        rw [isVisibleVertex_iff]
        refine ⟨hu_not_chR, hq_hvR, ?_⟩
        rw [hR_eq, Finset.coe_singleton, convexHull_singleton, Set.disjoint_singleton_right]
        exact right_notMem_openSegment_of_ne huq
      refine ⟨[u, q], isMaximalVisibleVertexPath_iff.mpr
        ⟨isVisibleVertexPath_cons_cons_iff.mpr
          ⟨hu, hvis, isVisibleVertexPath_singleton_iff.mpr hq_hvR⟩, ?_⟩, rfl, rfl⟩
      have : n = 2 := by omega
      simp [hcard, this]
    · have hR2 : 2 ≤ R.card := by
        have hpos : 0 < R.card := Finset.card_pos.mpr ⟨q, hqR⟩
        omega
      have hR_ne : R.Nonempty := ⟨q, hqR⟩
      have hexists_w : ∃ w, w ≠ q ∧ IsVisibleVertex R u w := by
        by_cases hcol : Collinear ℝ (insert u (R : Set (EuclideanSpace ℝ (Fin 2))))
        · obtain ⟨w, hw_vis⟩ := exists_isVisibleVertex hR_ne hu_not_chR
          by_cases hwq : w ≠ q
          · exact ⟨w, hwq, hw_vis⟩
          · push Not at hwq
            exfalso
            rw [hwq] at hw_vis
            have hT_eq : insert u (R : Set (EuclideanSpace ℝ (Fin 2))) = (T : Set _) := by
              ext x
              simp only [Set.mem_insert_iff, Finset.mem_coe, R, Finset.mem_erase]
              by_cases hxu : x = u <;> simp [hxu, huT]
            rw [hT_eq] at hcol
            have hR_er_ne : (R.erase q).Nonempty := by
              have : 0 < (R.erase q).card := by rw [Finset.card_erase_of_mem hqR]; omega
              exact Finset.card_pos.mp this
            obtain ⟨x, hx⟩ := hR_er_ne
            have hxq : x ≠ q := (Finset.mem_erase.mp hx).1
            have hxR : x ∈ R := Finset.mem_of_mem_erase hx
            have hxu : x ≠ u := (Finset.mem_erase.mp hxR).1
            have hxT : x ∈ T := Finset.mem_of_mem_erase hxR
            rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
            rcases hcol with ⟨p₀, v, hv⟩
            obtain ⟨tu, htu⟩ := hv u (Finset.mem_coe.mpr huT)
            obtain ⟨tq, htq⟩ := hv q (Finset.mem_coe.mpr hqT)
            obtain ⟨tx, htx⟩ := hv x (Finset.mem_coe.mpr hxT)
            have htuq : tu ≠ tq := fun h ↦ huq (htu.trans (by rw [h, ← htq]))
            have htux : tu ≠ tx := fun h ↦ hxu (htx.trans (by rw [← h, ← htu]))
            have htqx : tq ≠ tx := fun h ↦ hxq (htx.trans (by rw [← h, ← htq]))
            have hopen_of_btwn : ∀ {a b c : EuclideanSpace ℝ (Fin 2)} {ta tb tc : ℝ},
                a = ta • v +ᵥ p₀ → b = tb • v +ᵥ p₀ → c = tc • v +ᵥ p₀ →
                (ta < tb ∧ tb < tc) ∨ (tc < tb ∧ tb < ta) → b ∈ openSegment ℝ a c := by
              intro a b c ta tb tc ha hb hc hord
              let s := (tb - ta) / (tc - ta)
              have hs0 : 0 < s := by
                rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact div_pos (by linarith) (by linarith)
                · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
              have hs1 : s < 1 := by
                rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [div_lt_one (by linarith)]; linarith
                · rw [div_lt_one_of_neg (by linarith)]; linarith
              refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
              rw [ha, hb, hc, vadd_eq_add, vadd_eq_add, vadd_eq_add]
              have hst : (1 - s) * ta + s * tc = tb := by
                dsimp only [s]
                have hne : tc - ta ≠ 0 := by rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
                field_simp [hne]; ring
              calc
                (1 - s) • (ta • v + p₀) + s • (tc • v + p₀)
                    = ((1 - s) * ta + s * tc) • v + ((1 - s) + s) • p₀ := by
                      rw [smul_add, smul_add, smul_smul, smul_smul, add_smul, add_smul]; abel
                _ = tb • v + p₀ := by rw [hst, show (1 - s) + s = 1 by ring, one_smul]
            have hbetw : (tu < tx ∧ tx < tq) ∨ (tq < tx ∧ tx < tu) := by
              by_contra hnot
              push Not at hnot
              rcases lt_or_gt_of_ne htuq with hlt | hgt
              · rcases lt_or_gt_of_ne htux with hlt' | hgt'
                · have hqx : tq < tx := lt_of_le_of_ne (hnot.1 hlt') htqx
                  have hq_open := hopen_of_btwn htu htq htx (Or.inl ⟨hlt, hqx⟩)
                  have heq := (mem_hullVertices_iff.mp hq).2.2
                    (subset_convexHull ℝ _ (Finset.mem_coe.mpr huT))
                    (subset_convexHull ℝ _ (Finset.mem_coe.mpr hxT)) hq_open
                  exact huq heq
                · have hu_open := hopen_of_btwn htx htu htq (Or.inl ⟨hgt', hlt⟩)
                  have heq := (mem_hullVertices_iff.mp hu).2.2
                    (subset_convexHull ℝ _ (Finset.mem_coe.mpr hxT))
                    (subset_convexHull ℝ _ (Finset.mem_coe.mpr hqT)) hu_open
                  exact hxu heq
              · rcases lt_or_gt_of_ne htux with hlt' | hgt'
                · have hu_open := hopen_of_btwn htq htu htx (Or.inl ⟨hgt, hlt'⟩)
                  have heq := (mem_hullVertices_iff.mp hu).2.2
                    (subset_convexHull ℝ _ (Finset.mem_coe.mpr hqT))
                    (subset_convexHull ℝ _ (Finset.mem_coe.mpr hxT)) hu_open
                  exact huq heq.symm
                · have hqx : tx < tq := by
                    by_contra hle
                    push Not at hle
                    have hlt_qx : tq < tx := lt_of_le_of_ne hle htqx
                    linarith [hnot.2 hlt_qx]
                  have hq_open := hopen_of_btwn htx htq htu (Or.inl ⟨hqx, hgt⟩)
                  have heq := (mem_hullVertices_iff.mp hq).2.2
                    (subset_convexHull ℝ _ (Finset.mem_coe.mpr hxT))
                    (subset_convexHull ℝ _ (Finset.mem_coe.mpr huT)) hq_open
                  exact hxq heq
            have hx_open := hopen_of_btwn htu htx htq hbetw
            exact Set.disjoint_left.mp (isVisibleVertex_iff.mp hw_vis).2.2 hx_open
              (subset_convexHull ℝ _ (Finset.mem_coe.mpr hxR))
        · obtain ⟨w₁, w₂, hne, hv1, hv2⟩ :=
            exists_two_isVisibleVertex_of_not_collinear hR_ne hu_not_chR hcol
          by_cases h1 : w₁ ≠ q
          · exact ⟨w₁, h1, hv1⟩
          · push Not at h1
            exact ⟨w₂, fun h2 ↦ hne (h1.trans h2.symm), hv2⟩
      obtain ⟨w, hwq, hw_vis⟩ := hexists_w
      have hlt_n : R.card < n := by omega
      obtain ⟨l', hl'_max, hl'_head, hl'_last⟩ :=
        ih R.card hlt_n R w q rfl (isVisibleVertex_iff.mp hw_vis).2.1 hq_hvR hwq
      rw [isMaximalVisibleVertexPath_iff] at hl'_max
      rcases hl'_max with ⟨hl'_vis, hl'_len⟩
      cases l' with
      | nil => simp at hl'_head
      | cons w' tail =>
        simp only [List.head?_cons, Option.some.injEq] at hl'_head
        subst hl'_head
        refine ⟨u :: w' :: tail, isMaximalVisibleVertexPath_iff.mpr
          ⟨isVisibleVertexPath_cons_cons_iff.mpr ⟨hu, hw_vis, hl'_vis⟩, ?_⟩, rfl, ?_⟩
        · simp only [List.length_cons] at hl'_len ⊢
          omega
        · simpa using hl'_last

/-- **Lemma `lem:count-vv`** (Section 3.3, L280–290): for every non-collinear finite point set
`S`, the number of undirected non-crossing Hamiltonian paths satisfies
`3 * 2 ^ offline S ≤ 2 * numNoncrossingHamPaths S` (i.e. `#ham(S) ≥ (3 / 2) * 2^{offline(S)}`). -/
theorem three_mul_two_pow_offline_le_two_mul_numNoncrossingHamPaths
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    3 * 2 ^ offline S ≤ 2 * numNoncrossingHamPaths S := by
  classical
  have hprefix_count : ∀ d : ℕ, d ≤ offline S →
      ∃ L : Finset (List (EuclideanSpace ℝ (Fin 2))),
        3 * 2 ^ d ≤ L.card ∧
        ∀ l ∈ L, IsVisibleVertexPath S l ∧ l.length = d + 1 := by
    intro d
    induction d with
    | zero =>
      intro _
      let L : Finset (List (EuclideanSpace ℝ (Fin 2))) :=
        (hullVertices S).image (fun v ↦ [v])
      refine ⟨L, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h)]
        simpa using three_le_card_hullVertices_of_not_collinear hnc
      · intro l hl
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hl
        exact ⟨isVisibleVertexPath_singleton_iff.mpr hv, rfl⟩
    | succ d ih =>
      intro hd
      obtain ⟨L, hLcard, hLprop⟩ := ih (Nat.le_of_succ_le hd)
      have hbranch : ∀ l ∈ L, ∃ q₁ q₂ : EuclideanSpace ℝ (Fin 2),
          q₁ ≠ q₂ ∧ IsVisibleVertexPath S (l ++ [q₁]) ∧ IsVisibleVertexPath S (l ++ [q₂]) := by
        intro l hl
        obtain ⟨hl_vis, hl_len⟩ := hLprop l hl
        obtain ⟨hnodup, hsub⟩ := hl_vis.nodup_and_subset
        have hl_ne : l ≠ [] := fun h ↦ by simp [h] at hl_len
        have hlast_ne : l.getLast? ≠ none := mt List.getLast?_eq_none_iff.mp hl_ne
        obtain ⟨p, hp_last⟩ := Option.ne_none_iff_exists'.mp hlast_ne
        have hrem_ne : (S \ l.toFinset).Nonempty := by
          have hcard_lt : l.toFinset.card < S.card := by
            rw [List.toFinset_card_of_nodup hnodup, hl_len]
            have h2 : ∃ a ∈ S, ∃ b ∈ S, a ≠ b := by
              by_contra h1
              push Not at h1
              exact hnc (collinear_of_subsingleton fun a ha b hb ↦
                h1 a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb))
            obtain ⟨a, ha, b, hb, hab⟩ := h2
            have hcol_ab : Collinear ℝ (((S \ (S \ {a, b}) : Finset _) :
                Set (EuclideanSpace ℝ (Fin 2)))) := by
              have : S \ (S \ {a, b}) = {a, b} := by
                ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨_, hnot⟩; tauto
                · rintro (rfl | rfl) <;> simp [ha, hb]
              rw [this, Finset.coe_pair]
              exact collinear_pair ℝ a b
            have hoff_le : offline S ≤ (S \ {a, b}).card :=
              offline_le_card_of_collinear Finset.sdiff_subset hcol_ab
            have hpair_sub : ({a, b} : Finset _) ⊆ S := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have hcs : (S \ {a, b}).card = S.card - 2 := by
              rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair hab]
            omega
          exact Finset.sdiff_nonempty.mpr fun h ↦ by have := Finset.card_le_card h; omega
        have hp_not_ch := last_notMem_convexHull_sdiff hl_vis hp_last
        have hnc_ins : ¬ Collinear ℝ (insert p ((S \ l.toFinset : Finset _) : Set _)) := by
          intro hcol_ins
          let K := l.toFinset.erase p
          have hp_mem_l : p ∈ l := List.mem_of_getLast? hp_last
          have hp_mem_f : p ∈ l.toFinset := List.mem_toFinset.mpr hp_mem_l
          have hKS : K ⊆ S := (Finset.erase_subset p _).trans
            (fun x hx ↦ hsub x (List.mem_toFinset.mp hx))
          have hSdiff : (S \ K : Finset _) = insert p (S \ l.toFinset) := by
            ext x
            simp only [K, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
              List.mem_toFinset]
            constructor
            · rintro ⟨hxS, hnot⟩
              by_cases hxp : x = p
              · exact Or.inl hxp
              · exact Or.inr ⟨hxS, fun hxl ↦ hnot ⟨hxp, hxl⟩⟩
            · intro hx
              rcases hx with hxp | ⟨hxS, hnot⟩
              · rw [hxp]
                exact ⟨hsub p hp_mem_l, fun h ↦ h.1 rfl⟩
              · exact ⟨hxS, fun h ↦ hnot h.2⟩
          have hcol_K : Collinear ℝ (((S \ K : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))) := by
            rw [hSdiff, Finset.coe_insert]
            exact hcol_ins
          have hoff_le := offline_le_card_of_collinear hKS hcol_K
          have hKcard : K.card = d := by
            rw [Finset.card_erase_of_mem hp_mem_f, List.toFinset_card_of_nodup hnodup, hl_len]
            omega
          omega
        obtain ⟨q₁, q₂, hne, hv1, hv2⟩ :=
          exists_two_isVisibleVertex_of_not_collinear hrem_ne hp_not_ch hnc_ins
        exact ⟨q₁, q₂, hne,
          hl_vis.append_visible (by simpa [hp_last] using hv1),
          hl_vis.append_visible (by simpa [hp_last] using hv2)⟩
      let extPair : List (EuclideanSpace ℝ (Fin 2)) →
          Finset (List (EuclideanSpace ℝ (Fin 2))) := fun l ↦
        if hl : l ∈ L then
          let q₁ := (hbranch l hl).choose
          let q₂ := (hbranch l hl).choose_spec.choose
          {l ++ [q₁], l ++ [q₂]}
        else ∅
      let L' : Finset (List (EuclideanSpace ℝ (Fin 2))) := L.biUnion extPair
      refine ⟨L', ?_, ?_⟩
      · have hpw : (L : Set _).PairwiseDisjoint extPair := by
          intro l₁ hl₁ l₂ hl₂ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx₁ hx₂
          have hl₁' : l₁ ∈ L := Finset.mem_coe.mp hl₁
          have hl₂' : l₂ ∈ L := Finset.mem_coe.mp hl₂
          have h1 : x = l₁ ++ [(hbranch l₁ hl₁').choose] ∨
              x = l₁ ++ [(hbranch l₁ hl₁').choose_spec.choose] := by
            have hx₁' : x ∈ extPair l₁ := hx₁
            dsimp only [extPair] at hx₁'
            simp only [hl₁', ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hx₁'
            exact hx₁'
          have h2 : x = l₂ ++ [(hbranch l₂ hl₂').choose] ∨
              x = l₂ ++ [(hbranch l₂ hl₂').choose_spec.choose] := by
            have hx₂' : x ∈ extPair l₂ := hx₂
            dsimp only [extPair] at hx₂'
            simp only [hl₂', ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hx₂'
            exact hx₂'
          have hdrop : ∀ a b, l₁ ++ [a] = l₂ ++ [b] → l₁ = l₂ := by
            intro a b heq
            have := congrArg List.dropLast heq
            simpa using this
          rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> exact hne (hdrop _ _ h)
        rw [Finset.card_biUnion hpw]
        have heach : ∀ l ∈ L, 2 ≤ (extPair l).card := by
          intro l hl
          simp only [extPair, hl, ↓reduceDIte]
          have hne_q : (hbranch l hl).choose ≠ (hbranch l hl).choose_spec.choose :=
            (hbranch l hl).choose_spec.choose_spec.1
          rw [Finset.card_pair (fun heq ↦ hne_q (by simpa using heq))]
        have hsum := Finset.sum_le_sum heach
        rw [Finset.sum_const, smul_eq_mul] at hsum
        calc
          3 * 2 ^ (d + 1) = 2 * (3 * 2 ^ d) := by ring
          _ ≤ 2 * L.card := by omega
          _ = L.card * 2 := by ring
          _ ≤ ∑ l ∈ L, (extPair l).card := hsum
      · intro l' hl'
        obtain ⟨l, hlL, hl'_mem⟩ := Finset.mem_biUnion.mp hl'
        simp only [extPair, hlL, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hl'_mem
        rcases hl'_mem with rfl | rfl
        · exact ⟨(hbranch l hlL).choose_spec.choose_spec.2.1, by simp [(hLprop l hlL).2]⟩
        · exact ⟨(hbranch l hlL).choose_spec.choose_spec.2.2, by simp [(hLprop l hlL).2]⟩
  obtain ⟨L, hLcard, hLprop⟩ := hprefix_count (offline S) le_rfl
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    exact hnc (by simpa using collinear_empty ℝ (EuclideanSpace ℝ (Fin 2)))
  let extMax : {l // l ∈ L} → {m : List (EuclideanSpace ℝ (Fin 2)) // IsHamiltonianPathSeq S m} :=
    fun ⟨l, hl⟩ ↦
      let h := (hLprop l hl).1.exists_extend_to_maximal
      ⟨h.choose, h.choose_spec.2.isHamiltonianPathSeq hS_ne⟩
  have hext_inj : Function.Injective extMax := by
    rintro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ heq
    have hm : (extMax ⟨l₁, hl₁⟩).1 = (extMax ⟨l₂, hl₂⟩).1 := congrArg Subtype.val heq
    obtain ⟨t₁, ht₁⟩ := (hLprop l₁ hl₁).1.exists_extend_to_maximal.choose_spec.1
    obtain ⟨t₂, ht₂⟩ := (hLprop l₂ hl₂).1.exists_extend_to_maximal.choose_spec.1
    have happ : l₁ ++ t₁ = l₂ ++ t₂ := ht₁.trans (hm.trans ht₂.symm)
    have hlen : l₁.length = l₂.length := by rw [(hLprop l₁ hl₁).2, (hLprop l₂ hl₂).2]
    have hl_eq : l₁ = l₂ := (List.append_inj happ hlen).1
    exact Subtype.ext hl_eq
  let toHam : {l // l ∈ L} → NoncrossingHamPath S := fun x ↦
    NoncrossingHamPath.mk (extMax x).1 (extMax x).2
  have hfiber : ∀ P : NoncrossingHamPath S,
      (Finset.univ.filter (fun x : {l // l ∈ L} ↦ toHam x = P)).card ≤ 2 := by
    intro P
    by_contra hgt
    push Not at hgt
    obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
    have heq₁ : toHam x₁ = P := (Finset.mem_filter.mp hx₁).2
    have heq₂ : toHam x₂ = P := (Finset.mem_filter.mp hx₂).2
    have heq₃ : toHam x₃ = P := (Finset.mem_filter.mp hx₃).2
    have hrel12 : (extMax x₁).1 = (extMax x₂).1 ∨ (extMax x₁).1 = (extMax x₂).1.reverse :=
      (NoncrossingHamPath.mk_eq_mk_iff (extMax x₁).2 (extMax x₂).2).mp (heq₁.trans heq₂.symm)
    have hrel13 : (extMax x₁).1 = (extMax x₃).1 ∨ (extMax x₁).1 = (extMax x₃).1.reverse :=
      (NoncrossingHamPath.mk_eq_mk_iff (extMax x₁).2 (extMax x₃).2).mp (heq₁.trans heq₃.symm)
    rcases hrel12 with h12m | h12r
    · exact h12 (hext_inj (Subtype.ext h12m))
    · rcases hrel13 with h13m | h13r
      · exact h13 (hext_inj (Subtype.ext h13m))
      · have h23m : (extMax x₂).1 = (extMax x₃).1 :=
          List.reverse_injective (h12r.symm.trans h13r)
        exact h23 (hext_inj (Subtype.ext h23m))
  let := Fintype.ofFinite (NoncrossingHamPath S)
  have hsum_fibers :
      (Finset.univ : Finset {l // l ∈ L}).card =
        ∑ P : NoncrossingHamPath S,
          (Finset.univ.filter (fun x : {l // l ∈ L} ↦ toHam x = P)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp
    · intro P₁ _ P₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hle_sum :
      ∑ P : NoncrossingHamPath S,
        (Finset.univ.filter (fun x : {l // l ∈ L} ↦ toHam x = P)).card ≤
      ∑ _P : NoncrossingHamPath S, 2 :=
    Finset.sum_le_sum fun P _ ↦ hfiber P
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at hle_sum
  have hcard_sub : (Finset.univ : Finset {l // l ∈ L}).card = L.card := by simp
  rw [hcard_sub] at hsum_fibers
  rw [numNoncrossingHamPaths_eq]
  linarith

end Papers.arxiv_2303_00147
