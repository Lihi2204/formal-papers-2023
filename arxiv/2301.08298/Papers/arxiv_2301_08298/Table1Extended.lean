module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marta Llorente, María Eugenia Mera, and Manuel Morán, "On the Centred Hausdorff Measure of the
Sierpinski Gasket", arXiv:2301.08298, https://arxiv.org/abs/2301.08298 (2023). Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2301_08298.DiscreteCounter

/-!
# Table 1 ($k = 6$) Exact Outputs and Reusable Discrete Grid Certificate Infrastructure

This module formalizes the exact Table 1 ($k = 6$) outputs of Marta Llorente, María Eugenia Mera,
and Manuel Morán, *"On the Centred Hausdorff Measure of the Sierpinski Gasket"*
(`arXiv:2301.08298`), together with reusable `QCert` branch-and-bound certificate machinery for
discrete grid searches:

1. **Minimizing ball and exact Table 1 ($k = 6$) values**:
   - `table1Point6`: $x_6 = f_{010}(z_2) = \mathrm{triPt}(1/4, 1/8) = (5/16, \sqrt{3}/16)$.
   - `table1Radius6`: $d_6 = \sqrt{21} / 32 \in [0.143205, 0.143206]$.
   - `discreteCenteredApprox_6_eq`: $C_6 = (27 / 4) (\sqrt{21} / 16)^s \in [0.930363, 0.930364]$.
   - `discreteCenteredUpperBound_6_eq`:
     $C_6^{\sup} = (729 / 80) (\sqrt{21} / 16)^s \in [1.255990, 1.255991]$.
   - `discreteCenteredLowerBound_6_bounds`: $0.622414 \le C_6^{\inf} \le 0.622415$.
   - `table1_k6_theorem10`: Theorem 10 instantiated at $(x_6, d_6)$.
-/

public section

namespace Papers.arxiv_2301_08298

open Dynamics MeasureTheory PaperLib.MeasureTheory Set Metric
open scoped ENNReal

section DiscreteGridInfrastructure

/-- Pure `Nat` predicate testing whether `(u, v)` is the integer coordinate of a word of length
`m` in the triangular lattice. -/
@[expose]
def isWordCoord : ℕ → ℕ → ℕ → Bool
  | 0, u, v => u == 0 && v == 0
  | m + 1, u, v => (u % 2 + v % 2 ≤ 1) && isWordCoord m (u / 2) (v / 2)

lemma isWordCoord_wordCoord (w : Word (Fin 3)) :
    isWordCoord w.length (wordCoord w).1 (wordCoord w).2 = true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases ha with rfl | rfl | rfl
    · rw [wordCoord_append_zero, List.length_append, List.length_singleton]
      dsimp [isWordCoord]
      have h1 : (2 * (wordCoord w).1) % 2 = 0 := by omega
      have h2 : (2 * (wordCoord w).2) % 2 = 0 := by omega
      have h3 : (2 * (wordCoord w).1) / 2 = (wordCoord w).1 := by omega
      have h4 : (2 * (wordCoord w).2) / 2 = (wordCoord w).2 := by omega
      simp [h1, h2, h3, h4, ih]
    · rw [wordCoord_append_one, List.length_append, List.length_singleton]
      dsimp [isWordCoord]
      have h1 : (2 * (wordCoord w).1 + 1) % 2 = 1 := by omega
      have h2 : (2 * (wordCoord w).2) % 2 = 0 := by omega
      have h3 : (2 * (wordCoord w).1 + 1) / 2 = (wordCoord w).1 := by omega
      have h4 : (2 * (wordCoord w).2) / 2 = (wordCoord w).2 := by omega
      simp [h1, h2, h3, h4, ih]
    · rw [wordCoord_append_two, List.length_append, List.length_singleton]
      dsimp [isWordCoord]
      have h1 : (2 * (wordCoord w).1) % 2 = 0 := by omega
      have h2 : (2 * (wordCoord w).2 + 1) % 2 = 1 := by omega
      have h3 : (2 * (wordCoord w).1) / 2 = (wordCoord w).1 := by omega
      have h4 : (2 * (wordCoord w).2 + 1) / 2 = (wordCoord w).2 := by omega
      simp [h1, h2, h3, h4, ih]

/-- Pure `Nat` predicate characterizing lattice coordinates `(a, b)` of vertices in
`sierpinskiApproxSet (m + 1)`. -/
@[expose]
def isApproxGrid (m a b : ℕ) : Bool :=
  isWordCoord m a b || (0 < a && isWordCoord m (a - 1) b) || (0 < b && isWordCoord m a (b - 1))

lemma mem_sierpinskiApproxSet_triPt_grid {m : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiApproxSet (m + 1)) :
    ∃ a b : ℕ, x = triPt ((a : ℝ) / (2 : ℝ) ^ m) ((b : ℝ) / (2 : ℝ) ^ m) ∧
      isApproxGrid m a b = true := by
  rw [sierpinskiApproxSet_eq_iUnion_wordMap (by omega : 1 ≤ m + 1)] at hx
  rcases Set.mem_iUnion₂.mp hx with ⟨w, hw, _, ⟨j, rfl⟩, rfl⟩
  have hlen : w.length = m := mem_sierpinskiWordsFinset_iff.mp hw
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · refine ⟨(wordCoord w).1, (wordCoord w).2, ?_, ?_⟩
    · rw [← triPt_zero_zero, wordMap_triPt, hlen]; simp
    · dsimp [isApproxGrid]
      simp [hlen ▸ isWordCoord_wordCoord w]
  · refine ⟨(wordCoord w).1 + 1, (wordCoord w).2, ?_, ?_⟩
    · rw [← triPt_one_zero, wordMap_triPt, hlen]; simp
    · dsimp [isApproxGrid]
      simp [hlen ▸ isWordCoord_wordCoord w]
  · refine ⟨(wordCoord w).1, (wordCoord w).2 + 1, ?_, ?_⟩
    · rw [← triPt_zero_one, wordMap_triPt, hlen]; simp
    · dsimp [isApproxGrid]
      simp [hlen ▸ isWordCoord_wordCoord w]

lemma sierpinskiCylinder_zero_one_triPt_bounds_m {m a b : ℕ} (hm : 2 ≤ m)
    (hx : triPt ((a : ℝ) / (2 : ℝ) ^ m) ((b : ℝ) / (2 : ℝ) ^ m) ∈ sierpinskiCylinder [0, 1]) :
    2 ^ (m - 2) ≤ a ∧ a + b ≤ 2 ^ (m - 1) := by
  rcases hx with ⟨z, hzS, hzw⟩
  obtain ⟨u, v, hu0, hv0, huv, rfl⟩ :=
    mem_sierpinskiTriangle_triPt (sierpinskiGasket_subset_sierpinskiTriangle hzS)
  have hwc : wordCoord [0, 1] = (1, 0) := rfl
  have hlen : ([0, 1] : Word (Fin 3)).length = 2 := rfl
  rw [wordMap_triPt, hwc, hlen] at hzw
  obtain ⟨h1, h2⟩ := triPt_inj hzw
  dsimp only at h1 h2
  push_cast at h1 h2
  norm_num at h1 h2
  have hp2 : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 2) * 4 := by
    rw [show m = (m - 2) + 2 by omega, pow_add]; norm_num
  have hp1 : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
    rw [show m = (m - 1) + 1 by omega, pow_add]; norm_num
  have ha_ge : ((2 ^ (m - 2) : ℕ) : ℝ) ≤ a := by
    rw [div_eq_div_iff (by positivity) (by positivity)] at h1
    push_cast
    nlinarith [hp2, show (0 : ℝ) < (2 : ℝ) ^ (m - 2) by positivity]
  have hab_le : (a : ℝ) + b ≤ ((2 ^ (m - 1) : ℕ) : ℝ) := by
    have hsum : ((a : ℝ) + b) / (2 : ℝ) ^ m = (1 + u + v) / 4 := by
      have : (a : ℝ) / (2 : ℝ) ^ m + (b : ℝ) / (2 : ℝ) ^ m = ((a : ℝ) + b) / (2 : ℝ) ^ m := by
        ring
      linarith
    rw [div_eq_div_iff (by positivity) (by positivity)] at hsum
    push_cast
    nlinarith [hp1, show (0 : ℝ) < (2 : ℝ) ^ (m - 1) by positivity]
  exact ⟨by exact_mod_cast ha_ge, by exact_mod_cast hab_le⟩

/-- Pure `Nat` triangular quadratic form $(c - a)^2 + (c - a)(e - b) + (e - b)^2$. -/
@[expose]
def natTriSqDiff (a b c e : ℕ) : ℕ :=
  let du : ℤ := (c : ℤ) - a
  let dv : ℤ := (e : ℤ) - b
  (du * du + du * dv + dv * dv).toNat

lemma natTriSqDiff_eq_real (a b c e : ℕ) :
    ((natTriSqDiff a b c e : ℕ) : ℝ) =
      (((c : ℝ) - a) ^ 2 + ((c : ℝ) - a) * ((e : ℝ) - b) + ((e : ℝ) - b) ^ 2) := by
  let du : ℤ := (c : ℤ) - a
  let dv : ℤ := (e : ℤ) - b
  have hnn : 0 ≤ du * du + du * dv + dv * dv := by
    nlinarith [sq_nonneg (2 * du + dv), sq_nonneg dv]
  have hcast : ((natTriSqDiff a b c e : ℕ) : ℤ) = du * du + du * dv + dv * dv := by
    dsimp [natTriSqDiff]
    exact Int.toNat_of_nonneg hnn
  have hR : ((natTriSqDiff a b c e : ℕ) : ℝ) = ((du * du + du * dv + dv * dv : ℤ) : ℝ) := by
    exact_mod_cast hcast
  rw [hR]
  dsimp [du, dv]
  push_cast
  ring

lemma inv_closedBallDensity_approx_eq_div_local {k : ℕ} (hk : 1 ≤ k)
    (x : EuclideanSpace ℝ (Fin 2)) {d : ℝ} (hd : 0 < d) :
    ((closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim x d)⁻¹).toReal =
      (2 * d) ^ sierpinskiDim / (sierpinskiApproxMeasure k (Metric.closedBall x d)).toReal := by
  have h2d_pos : ENNReal.ofReal (2 * d) ^ sierpinskiDim ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
  have hmeas_ne_top : sierpinskiApproxMeasure k (Metric.closedBall x d) ≠ ⊤ := by
    have hprob : IsProbabilityMeasure (sierpinskiApproxMeasure k) :=
      isProbabilityMeasure_sierpinskiApproxMeasure hk
    exact measure_ne_top _ _
  rw [closedBallDensity_def, ENNReal.inv_div (Or.inr hmeas_ne_top) (Or.inl h2d_pos),
    ENNReal.toReal_div, ENNReal.ofReal_rpow_of_pos (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

/-- Interval-list certificate for checking `approxTipCountSq` inequalities across
discrete radius intervals covering `[lo, hi]`. -/
@[expose]
def QCert : Type := List (ℕ × ℕ × ℕ × ℕ)

/-- Singleton interval leaf `(qlo, qhi, rhi, flag)` of a `QCert`. -/
@[expose]
def QCert.leaf (qlo qhi rhi flag : ℕ) : QCert := [(qlo, qhi, rhi, flag)]

/-- Concatenation of two adjacent `QCert` interval certificates. -/
@[expose]
def QCert.node (_mid : ℕ) (l r : QCert) : QCert := List.append l r

/-- Leaf check for `QCert`, testing `cnt ≤ cntStar` or
`cnt^dExp * qStar^pExp ≤ cntStar^dExp * lo^pExp`. -/
@[expose]
def checkQCertLeaf (M fuel qStar cntStar a b lo hi rhi flag : ℕ) : Bool :=
  (hi ≤ rhi * rhi) &&
  let cnt := approxTipCountSq a b M hi (M * M) rhi M fuel 0 0 1
  if flag == 0 then qStar ≤ lo && cnt ≤ cntStar
  else if flag == 1 then hi < qStar && cnt ^ 5 * qStar ^ 4 ≤ cntStar ^ 5 * lo ^ 4
  else if flag == 2 then
    hi < qStar && natPowAux cnt 7 82 * natPowAux qStar 7 65 ≤
      natPowAux cntStar 7 82 * natPowAux lo 7 65
  else if flag == 3 then
    hi < qStar && natPowAux cnt 10 612 * natPowAux qStar 10 485 ≤
      natPowAux cntStar 10 612 * natPowAux lo 10 485
  else if flag == 4 then qStar ≤ lo && cnt ^ 4 * qStar ^ 3 ≤ cntStar ^ 4 * lo ^ 3
  else if flag == 5 then
    qStar ≤ lo && natPowAux cnt 10 665 * natPowAux qStar 10 527 ≤
      natPowAux cntStar 10 665 * natPowAux lo 10 527
  else if flag == 6 then
    hi < qStar && natPowAux cnt 5 29 * natPowAux qStar 5 23 ≤
      natPowAux cntStar 5 29 * natPowAux lo 5 23
  else if flag == 7 then
    qStar ≤ lo && natPowAux cnt 5 24 * natPowAux qStar 5 19 ≤
      natPowAux cntStar 5 24 * natPowAux lo 5 19
  else if flag == 8 then
    qStar ≤ lo && natPowAux cnt 6 53 * natPowAux qStar 6 42 ≤
      natPowAux cntStar 6 53 * natPowAux lo 6 42
  else false

/-- Recursive validator for a `QCert` interval list covering `[lo, hi]`. -/
@[expose]
def checkQCertAux (M fuel qStar cntStar a b : ℕ) :
    ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, _, [] => false
  | lo, hi, [(qlo, qhi, rhi, flag)] =>
      qlo == lo && qhi == hi && checkQCertLeaf M fuel qStar cntStar a b lo hi rhi flag
  | lo, hi, (qlo, qhi, rhi, flag) :: (h :: t) =>
      qlo == lo && qlo ≤ qhi && qhi < hi &&
        checkQCertLeaf M fuel qStar cntStar a b lo qhi rhi flag &&
        checkQCertAux M fuel qStar cntStar a b (qhi + 1) hi (h :: t)

/-- Validator for a `QCert` certificate covering `[lo, hi]`. -/
@[expose]
def checkQCert (M fuel qStar cntStar a b lo hi : ℕ) (c : QCert) : Bool :=
  checkQCertAux M fuel qStar cntStar a b lo hi c

/-- Validates all `(a, b, c)` certificates in a list over `[qmin, qmax]`. -/
@[expose]
def checkGridCert (M fuel qStar cntStar qmin qmax : ℕ) : List (ℕ × ℕ × QCert) → Bool
  | [] => true
  | (a, b, c) :: rest =>
      checkQCert M fuel qStar cntStar a b qmin qmax c &&
      checkGridCert M fuel qStar cntStar qmin qmax rest

/-- Checks whether `(a, b)` appears in `certs`. -/
@[expose]
def gridContains (a b : ℕ) : List (ℕ × ℕ × QCert) → Bool
  | [] => false
  | (a', b', _) :: rest => (a' == a && b' == b) || gridContains a b rest

/-- Checks that every `(a, b)` in `[aMin .. aMax]` with `a + b ≤ aMax` and `isApproxGrid m a b`
is present in `certs`. -/
@[expose]
def coversApproxGrid (m aMin aMax : ℕ) (certs : List (ℕ × ℕ × QCert)) : Bool :=
  (List.range (aMax + 1)).all fun a ↦
    (List.range (aMax + 1)).all fun b ↦
      if aMin ≤ a && a + b ≤ aMax && isApproxGrid m a b then gridContains a b certs
      else true

lemma checkGridCert_mem {M fuel qStar cntStar qmin qmax : ℕ} :
    ∀ {certs : List (ℕ × ℕ × QCert)} {a b : ℕ} {c : QCert},
      (a, b, c) ∈ certs → checkGridCert M fuel qStar cntStar qmin qmax certs = true →
      checkQCert M fuel qStar cntStar a b qmin qmax c = true
  | [], _, _, _, hmem, _ => by simp at hmem
  | (a', b', c') :: rest, a, b, c, hmem, hchk => by
    dsimp [checkGridCert] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hmem with heq | hrest
    · cases heq; exact hchk.1
    · exact checkGridCert_mem hrest hchk.2

lemma gridContains_mem {a b : ℕ} :
    ∀ {certs : List (ℕ × ℕ × QCert)},
      gridContains a b certs = true → ∃ c : QCert, (a, b, c) ∈ certs
  | [], h => by simp [gridContains] at h
  | (a', b', c') :: rest, h => by
    dsimp [gridContains] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩ | hrest
    · exact ⟨c', by simp⟩
    · obtain ⟨c, hc⟩ := gridContains_mem hrest
      exact ⟨c, List.mem_cons_of_mem _ hc⟩

lemma coversApproxGrid_spec {m aMin aMax a b : ℕ} {certs : List (ℕ × ℕ × QCert)}
    (hcov : coversApproxGrid m aMin aMax certs = true)
    (ha : aMin ≤ a) (hab : a + b ≤ aMax) (hgrid : isApproxGrid m a b = true) :
    ∃ c : QCert, (a, b, c) ∈ certs := by
  dsimp [coversApproxGrid] at hcov
  simp only [List.all_eq_true, List.mem_range] at hcov
  have h1 := hcov a (by omega) b (by omega)
  have hcond : (decide (aMin ≤ a) && decide (a + b ≤ aMax) && isApproxGrid m a b) = true := by
    simp [ha, hab, hgrid]
  simp only [hcond, ↓reduceIte] at h1
  exact gridContains_mem h1

private lemma sierpinskiDim_lt_8_5 : sierpinskiDim < (8 / 5 : ℝ) :=
  sierpinskiDim_lt_485_306.trans (by norm_num)

private lemma sierpinskiDim_lt_65_41_local : sierpinskiDim < (65 / 41 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhiN : (3 : ℕ) ^ 41 < 2 ^ 65 := by decide
  have hhi : (3 : ℝ) ^ (41 : ℕ) < (2 : ℝ) ^ (65 : ℕ) := by exact_mod_cast hhiN
  rw [sierpinskiDim_def, div_lt_iff₀ hlog2]
  have hlog := Real.log_lt_log (by positivity) hhi
  simp only [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

private lemma sierpinskiDim_gt_3_2 : (3 / 2 : ℝ) < sierpinskiDim :=
  lt_trans (by norm_num) sierpinskiDim_gt_1054_665

private lemma checkQCertLeaf_sound {M fuel qStar cntStar a b lo hi rhi flag q : ℕ}
    (hM : 0 < M) (hqStar : 0 < qStar) (hcntStar : 0 < cntStar) (hlo : 0 < lo)
    (hq_lo : lo ≤ q) (hq_hi : q ≤ hi)
    (hchk : checkQCertLeaf M fuel qStar cntStar a b lo hi rhi flag = true)
    {d dStar : ℝ} (hd_pos : 0 < d) (hdStar_pos : 0 < dStar)
    (hd_sq : d ^ 2 = (q : ℝ) / ((M * M : ℕ) : ℝ))
    (hdStar_sq : dStar ^ 2 = (qStar : ℝ) / ((M * M : ℕ) : ℝ)) :
    (wordTipSum [] fuel (Metric.closedBall (triPt ((a : ℝ) / M) ((b : ℝ) / M)) d) : ℝ) *
        (2 * dStar) ^ sierpinskiDim ≤
      (cntStar : ℝ) * (2 * d) ^ sierpinskiDim := by
  dsimp [checkQCertLeaf] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hrhi_sq, hbranch⟩
  have hrhi_pos : 0 < rhi := by
    by_contra h0
    have hr0 : rhi = 0 := by omega
    subst hr0
    omega
  let cnt := approxTipCountSq a b M hi (M * M) rhi M fuel 0 0 1
  have hhi_sq_R : ((hi : ℕ) : ℝ) ≤ (rhi : ℝ) * rhi := by exact_mod_cast hrhi_sq
  have hd_hi_ball : Metric.closedBall (triPt ((a : ℝ) / M) ((b : ℝ) / M)) d ⊆
      Metric.closedBall (triPt ((a : ℝ) / M) ((b : ℝ) / M))
        (Real.sqrt ((hi : ℝ) / ((M * M : ℕ) : ℝ))) := by
    refine Metric.closedBall_subset_closedBall ?_
    rw [Real.le_sqrt (by positivity) (by positivity), hd_sq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hq_hi) (by positivity)
  let dHi := Real.sqrt ((hi : ℝ) / ((M * M : ℕ) : ℝ))
  have hdHi_nonneg : 0 ≤ dHi := Real.sqrt_nonneg _
  have hdHi_sq : dHi ^ 2 = (hi : ℝ) / ((M * M : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hdHi_le_rhi : dHi ≤ (rhi : ℝ) / M := by
    have hsq : dHi ^ 2 ≤ ((rhi : ℝ) / M) ^ 2 := by
      rw [hdHi_sq, div_pow, sq (rhi : ℝ), sq (M : ℝ)]
      push_cast
      exact div_le_div_of_nonneg_right hhi_sq_R (by positivity)
    exact le_of_sq_le_sq hsq (by positivity)
  have hcnt_eq := approxTipCountSq_eq_wordTipSum (cu := a) (cv := b) (cd := M)
    (r := dHi) (rSqN := hi) (rSqD := M * M) (rHiN := rhi) (rHiD := M)
    hM (by positivity) hM hdHi_nonneg hdHi_sq hdHi_le_rhi fuel []
  simp only [wordCoord_nil, List.length_nil, pow_zero] at hcnt_eq
  have hsum_le : wordTipSum [] fuel (Metric.closedBall (triPt ((a : ℝ) / M) ((b : ℝ) / M)) d) ≤
      cnt := by
    have hmeas :
        sierpinskiApproxMeasure (fuel + 1)
            (Metric.closedBall (triPt ((a : ℝ) / M) ((b : ℝ) / M)) d) ≤
          sierpinskiApproxMeasure (fuel + 1)
            (Metric.closedBall (triPt ((a : ℝ) / M) ((b : ℝ) / M)) dHi) :=
      measure_mono hd_hi_ball
    rw [sierpinskiApproxMeasure_eq_wordTipSum fuel Metric.isClosed_closedBall.measurableSet,
      sierpinskiApproxMeasure_eq_wordTipSum fuel Metric.isClosed_closedBall.measurableSet,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmeas
    have hpow_pos : (0 : ℝ) < (1 / 3 : ℝ) ^ (fuel + 1) := by positivity
    have hnat : ((wordTipSum [] fuel
        (Metric.closedBall (triPt ((a : ℝ) / M) ((b : ℝ) / M)) d) : ℕ) : ℝ) ≤
        (wordTipSum [] fuel
          (Metric.closedBall (triPt ((a : ℝ) / M) ((b : ℝ) / M)) dHi) : ℝ) :=
      le_of_mul_le_mul_right hmeas hpow_pos
    have hwt : wordTipSum [] fuel (Metric.closedBall (triPt ((a : ℝ) / M) ((b : ℝ) / M)) d) ≤
        wordTipSum [] fuel (Metric.closedBall (triPt ((a : ℝ) / M) ((b : ℝ) / M)) dHi) := by
      exact_mod_cast hnat
    exact hwt.trans hcnt_eq.symm.le
  have hsum_leR :
      (wordTipSum [] fuel (Metric.closedBall (triPt ((a : ℝ) / M) ((b : ℝ) / M)) d) : ℝ) ≤
        (cnt : ℝ) := by exact_mod_cast hsum_le
  have hM2_pos : (0 : ℝ) < ((M * M : ℕ) : ℝ) := by positivity
  have hx_pos : 0 < d / dStar := div_pos hd_pos hdStar_pos
  have hx_sq : (d / dStar) ^ 2 = (q : ℝ) / qStar := by
    rw [div_pow, hd_sq, hdStar_sq, div_div_div_cancel_right₀ hM2_pos.ne']
  have h2d_eq : (2 * d) ^ sierpinskiDim =
      (d / dStar) ^ sierpinskiDim * (2 * dStar) ^ sierpinskiDim := by
    rw [← Real.mul_rpow (div_nonneg hd_pos.le hdStar_pos.le) (by positivity)]
    congr 1; field_simp
  suffices hdiv : (cnt : ℝ) ≤ (cntStar : ℝ) * (d / dStar) ^ sierpinskiDim by
    calc (wordTipSum [] fuel (Metric.closedBall (triPt ((a : ℝ) / M) ((b : ℝ) / M)) d) : ℝ) *
          (2 * dStar) ^ sierpinskiDim
        ≤ (cnt : ℝ) * (2 * dStar) ^ sierpinskiDim := by gcongr
      _ ≤ ((cntStar : ℝ) * (d / dStar) ^ sierpinskiDim) * (2 * dStar) ^ sierpinskiDim := by
          gcongr
      _ = (cntStar : ℝ) * (2 * d) ^ sierpinskiDim := by rw [h2d_eq]; ring
  have h_of_ub : ∀ {pExp dExp : ℕ}, 0 < dExp → hi < qStar →
      sierpinskiDim ≤ ((2 * pExp : ℕ) : ℝ) / dExp →
      cnt ^ dExp * qStar ^ pExp ≤ cntStar ^ dExp * lo ^ pExp →
      (cnt : ℝ) ≤ (cntStar : ℝ) * (d / dStar) ^ sierpinskiDim := by
    intro pExp dExp hdExp hhi_lt hs_ub hineq
    have hx_lt1 : d / dStar < 1 := by
      rw [div_lt_one hdStar_pos]
      have hsq_lt : d ^ 2 < dStar ^ 2 := by
        rw [hd_sq, hdStar_sq]
        exact div_lt_div_of_pos_right (by exact_mod_cast (by omega : q < qStar)) hM2_pos
      exact lt_of_pow_lt_pow_left₀ 2 hdStar_pos.le hsq_lt
    have hrpow : (d / dStar) ^ (((2 * pExp : ℕ) : ℝ) / dExp) ≤ (d / dStar) ^ sierpinskiDim :=
      Real.rpow_le_rpow_of_exponent_ge hx_pos hx_lt1.le hs_ub
    have hineqR : (cnt : ℝ) ^ dExp * (qStar : ℝ) ^ pExp ≤ (cntStar : ℝ) ^ dExp * (lo : ℝ) ^ pExp :=
      by exact_mod_cast hineq
    have hpow : ((cnt : ℝ) / cntStar) ^ dExp ≤ (d / dStar) ^ (2 * pExp) := by
      rw [pow_mul, hx_sq, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      calc (cnt : ℝ) ^ dExp * (qStar : ℝ) ^ pExp
          ≤ (cntStar : ℝ) ^ dExp * (lo : ℝ) ^ pExp := hineqR
        _ ≤ (cntStar : ℝ) ^ dExp * (q : ℝ) ^ pExp := by gcongr
        _ = (q : ℝ) ^ pExp * (cntStar : ℝ) ^ dExp := mul_comm _ _
    have hrat := rat_le_rpow_of_nat hdExp hx_pos hpow
    have hmain : (cnt : ℝ) / cntStar ≤ (d / dStar) ^ sierpinskiDim := hrat.trans hrpow
    rw [div_le_iff₀ (by exact_mod_cast hcntStar), mul_comm] at hmain
    exact hmain
  have h_of_ub_aux : ∀ {kExp pExp dExp : ℕ}, 0 < dExp → pExp < 2 ^ kExp → dExp < 2 ^ kExp →
      hi < qStar → sierpinskiDim ≤ ((2 * pExp : ℕ) : ℝ) / dExp →
      natPowAux cnt kExp dExp * natPowAux qStar kExp pExp ≤
        natPowAux cntStar kExp dExp * natPowAux lo kExp pExp →
      (cnt : ℝ) ≤ (cntStar : ℝ) * (d / dStar) ^ sierpinskiDim := by
    intro kExp pExp dExp hdExp hp_lt hd_lt hhi_lt hs_ub hineq
    rw [natPowAux_eq_pow _ kExp dExp hd_lt, natPowAux_eq_pow _ kExp pExp hp_lt,
      natPowAux_eq_pow _ kExp dExp hd_lt, natPowAux_eq_pow _ kExp pExp hp_lt] at hineq
    exact h_of_ub hdExp hhi_lt hs_ub hineq
  have h_of_lb : ∀ {pExp dExp : ℕ}, 0 < dExp → qStar ≤ lo →
      ((2 * pExp : ℕ) : ℝ) / dExp ≤ sierpinskiDim →
      cnt ^ dExp * qStar ^ pExp ≤ cntStar ^ dExp * lo ^ pExp →
      (cnt : ℝ) ≤ (cntStar : ℝ) * (d / dStar) ^ sierpinskiDim := by
    intro pExp dExp hdExp hlo_ge hs_lb hineq
    have hx_ge1 : 1 ≤ d / dStar := by
      rw [one_le_div hdStar_pos]
      have hsq_le : dStar ^ 2 ≤ d ^ 2 := by
        rw [hd_sq, hdStar_sq]
        exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : qStar ≤ q)) (by positivity)
      exact le_of_sq_le_sq hsq_le hd_pos.le
    have hrpow : (d / dStar) ^ (((2 * pExp : ℕ) : ℝ) / dExp) ≤ (d / dStar) ^ sierpinskiDim :=
      Real.rpow_le_rpow_of_exponent_le hx_ge1 hs_lb
    have hineqR : (cnt : ℝ) ^ dExp * (qStar : ℝ) ^ pExp ≤ (cntStar : ℝ) ^ dExp * (lo : ℝ) ^ pExp :=
      by exact_mod_cast hineq
    have hpow : ((cnt : ℝ) / cntStar) ^ dExp ≤ (d / dStar) ^ (2 * pExp) := by
      rw [pow_mul, hx_sq, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      calc (cnt : ℝ) ^ dExp * (qStar : ℝ) ^ pExp
          ≤ (cntStar : ℝ) ^ dExp * (lo : ℝ) ^ pExp := hineqR
        _ ≤ (cntStar : ℝ) ^ dExp * (q : ℝ) ^ pExp := by gcongr
        _ = (q : ℝ) ^ pExp * (cntStar : ℝ) ^ dExp := mul_comm _ _
    have hrat := rat_le_rpow_of_nat hdExp hx_pos hpow
    have hmain : (cnt : ℝ) / cntStar ≤ (d / dStar) ^ sierpinskiDim := hrat.trans hrpow
    rw [div_le_iff₀ (by exact_mod_cast hcntStar), mul_comm] at hmain
    exact hmain
  have h_of_lb_aux : ∀ {kExp pExp dExp : ℕ}, 0 < dExp → pExp < 2 ^ kExp → dExp < 2 ^ kExp →
      qStar ≤ lo → ((2 * pExp : ℕ) : ℝ) / dExp ≤ sierpinskiDim →
      natPowAux cnt kExp dExp * natPowAux qStar kExp pExp ≤
        natPowAux cntStar kExp dExp * natPowAux lo kExp pExp →
      (cnt : ℝ) ≤ (cntStar : ℝ) * (d / dStar) ^ sierpinskiDim := by
    intro kExp pExp dExp hdExp hp_lt hd_lt hlo_ge hs_lb hineq
    rw [natPowAux_eq_pow _ kExp dExp hd_lt, natPowAux_eq_pow _ kExp pExp hp_lt,
      natPowAux_eq_pow _ kExp dExp hd_lt, natPowAux_eq_pow _ kExp pExp hp_lt] at hineq
    exact h_of_lb hdExp hlo_ge hs_lb hineq
  split_ifs at hbranch with hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbranch
    have hx_ge1 : 1 ≤ d / dStar := by
      rw [one_le_div hdStar_pos]
      have hsq_le : dStar ^ 2 ≤ d ^ 2 := by
        rw [hd_sq, hdStar_sq]
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast (by omega : qStar ≤ q)) (by positivity)
      exact le_of_sq_le_sq hsq_le hd_pos.le
    have hrpow_ge1 : 1 ≤ (d / dStar) ^ sierpinskiDim :=
      Real.one_le_rpow hx_ge1 sierpinskiDim_pos.le
    have hcnt_le : (cnt : ℝ) ≤ cntStar := by exact_mod_cast hbranch.2
    nlinarith [show (0 : ℝ) ≤ cntStar by positivity]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbranch
    exact h_of_ub (pExp := 4) (dExp := 5) (by decide) hbranch.1
      (by simpa using sierpinskiDim_lt_8_5.le) hbranch.2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbranch
    exact h_of_ub_aux (kExp := 7) (pExp := 65) (dExp := 82)
      (by decide) (by decide) (by decide) hbranch.1
      (by norm_num; linarith [sierpinskiDim_lt_65_41_local]) hbranch.2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbranch
    exact h_of_ub_aux (kExp := 10) (pExp := 485) (dExp := 612)
      (by decide) (by decide) (by decide) hbranch.1
      (by norm_num; linarith [sierpinskiDim_lt_485_306]) hbranch.2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbranch
    exact h_of_lb (pExp := 3) (dExp := 4) (by decide) hbranch.1
      (by norm_num; linarith [sierpinskiDim_gt_3_2]) hbranch.2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbranch
    exact h_of_lb_aux (kExp := 10) (pExp := 527) (dExp := 665)
      (by decide) (by decide) (by decide) hbranch.1
      (by norm_num; linarith [sierpinskiDim_gt_1054_665]) hbranch.2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbranch
    have hs_lt : sierpinskiDim ≤ ((2 * 23 : ℕ) : ℝ) / (29 : ℕ) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hN : (3 : ℕ) ^ 29 < 2 ^ 46 := by decide
      have hR : (3 : ℝ) ^ (29 : ℕ) < (2 : ℝ) ^ (46 : ℕ) := by exact_mod_cast hN
      have hlog := Real.log_lt_log (by positivity) hR
      simp only [Real.log_pow, Nat.cast_ofNat] at hlog
      rw [sierpinskiDim_def, div_le_iff₀ hlog2]
      norm_num; linarith
    exact h_of_ub_aux (kExp := 5) (pExp := 23) (dExp := 29)
      (by decide) (by decide) (by decide) hbranch.1 hs_lt hbranch.2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbranch
    have hs_gt : ((2 * 19 : ℕ) : ℝ) / (24 : ℕ) ≤ sierpinskiDim := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hN : (2 : ℕ) ^ 38 < 3 ^ 24 := by decide
      have hR : (2 : ℝ) ^ (38 : ℕ) < (3 : ℝ) ^ (24 : ℕ) := by exact_mod_cast hN
      have hlog := Real.log_lt_log (by positivity) hR
      simp only [Real.log_pow, Nat.cast_ofNat] at hlog
      rw [sierpinskiDim_def, le_div_iff₀ hlog2]
      norm_num; linarith
    exact h_of_lb_aux (kExp := 5) (pExp := 19) (dExp := 24)
      (by decide) (by decide) (by decide) hbranch.1 hs_gt hbranch.2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbranch
    have hs_gt : ((2 * 42 : ℕ) : ℝ) / (53 : ℕ) ≤ sierpinskiDim := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hN : (2 : ℕ) ^ 84 < 3 ^ 53 := by decide
      have hR : (2 : ℝ) ^ (84 : ℕ) < (3 : ℝ) ^ (53 : ℕ) := by exact_mod_cast hN
      have hlog := Real.log_lt_log (by positivity) hR
      simp only [Real.log_pow, Nat.cast_ofNat] at hlog
      rw [sierpinskiDim_def, le_div_iff₀ hlog2]
      norm_num; linarith
    exact h_of_lb_aux (kExp := 6) (pExp := 42) (dExp := 53)
      (by decide) (by decide) (by decide) hbranch.1 hs_gt hbranch.2

private lemma checkQCertAux_sound {M fuel qStar cntStar a b q : ℕ}
    (hM : 0 < M) (hqStar : 0 < qStar) (hcntStar : 0 < cntStar) :
    ∀ {lo hi : ℕ} (c : List (ℕ × ℕ × ℕ × ℕ)), 0 < lo → lo ≤ q → q ≤ hi →
      checkQCertAux M fuel qStar cntStar a b lo hi c = true →
      ∀ {d dStar : ℝ}, 0 < d → 0 < dStar →
        d ^ 2 = (q : ℝ) / ((M * M : ℕ) : ℝ) →
        dStar ^ 2 = (qStar : ℝ) / ((M * M : ℕ) : ℝ) →
        (wordTipSum [] fuel (Metric.closedBall (triPt ((a : ℝ) / M) ((b : ℝ) / M)) d) : ℝ) *
            (2 * dStar) ^ sierpinskiDim ≤
          (cntStar : ℝ) * (2 * d) ^ sierpinskiDim
  | _, _, [], _, _, _, hchk, _, _, _, _, _, _ => by simp [checkQCertAux] at hchk
  | lo, hi, [(qlo, qhi, rhi, flag)], hlo, hq_lo, hq_hi, hchk,
      d, dStar, hd, hdS, hd_sq, hdS_sq => by
    dsimp [checkQCertAux] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    exact checkQCertLeaf_sound hM hqStar hcntStar hlo hq_lo hq_hi hchk.2 hd hdS hd_sq hdS_sq
  | lo, hi, (qlo, qhi, rhi, flag) :: (h :: t), hlo, hq_lo, hq_hi, hchk,
      d, dStar, hd, hdS, hd_sq, hdS_sq => by
    dsimp [checkQCertAux] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨_, hlo_hi⟩, hhi_lt⟩, hleaf⟩, hrest⟩
    by_cases hqm : q ≤ qhi
    · exact checkQCertLeaf_sound hM hqStar hcntStar hlo hq_lo hqm hleaf hd hdS hd_sq hdS_sq
    · exact checkQCertAux_sound hM hqStar hcntStar (h :: t) (by omega) (by omega) hq_hi
        hrest hd hdS hd_sq hdS_sq

lemma checkQCert_sound {M fuel qStar cntStar a b q : ℕ}
    (hM : 0 < M) (hqStar : 0 < qStar) (hcntStar : 0 < cntStar)
    {lo hi : ℕ} (c : QCert) (hlo : 0 < lo) (hq_lo : lo ≤ q) (hq_hi : q ≤ hi)
    (hchk : checkQCert M fuel qStar cntStar a b lo hi c = true)
    {d dStar : ℝ} (hd : 0 < d) (hdS : 0 < dStar)
    (hd_sq : d ^ 2 = (q : ℝ) / ((M * M : ℕ) : ℝ))
    (hdS_sq : dStar ^ 2 = (qStar : ℝ) / ((M * M : ℕ) : ℝ)) :
    (wordTipSum [] fuel (Metric.closedBall (triPt ((a : ℝ) / M) ((b : ℝ) / M)) d) : ℝ) *
        (2 * dStar) ^ sierpinskiDim ≤
      (cntStar : ℝ) * (2 * d) ^ sierpinskiDim :=
  checkQCertAux_sound hM hqStar hcntStar c hlo hq_lo hq_hi hchk hd hdS hd_sq hdS_sq

end DiscreteGridInfrastructure

section Table1K6

private def k6Certs : List (ℕ × ℕ × QCert) :=
  [ (8, 0, .node 20 (.leaf 12 20 5 1) (.node 41 (.node 31 (.leaf 21 31 6 0) (.leaf 32 41 7 4))
      (.leaf 42 62 8 4))),
    (8, 1, .node 20 (.leaf 12 20 5 1) (.node 41 (.node 31 (.leaf 21 31 6 0) (.leaf 32 41 7 4))
      (.node 52 (.leaf 42 52 8 4) (.leaf 53 62 8 4)))),
    (8, 2, .node 20 (.node 16 (.leaf 12 16 5 1) (.leaf 17 20 5 1)) (.node 41 (.node 31 (.node 26
      (.leaf 21 26 6 0) (.leaf 27 31 6 4)) (.node 36 (.leaf 32 36 7 4) (.leaf 37 41 7 4))) (.node
      52 (.node 47 (.leaf 42 47 7 4) (.leaf 48 52 8 4)) (.leaf 53 62 8 4)))),
    (8, 3, .node 20 (.node 16 (.node 14 (.leaf 12 14 4 1) (.leaf 15 16 5 1)) (.leaf 17 20 5 1))
      (.node 41 (.node 31 (.node 26 (.leaf 21 26 6 0) (.node 29 (.leaf 27 29 6 4) (.leaf 30 31 6
      4))) (.node 36 (.leaf 32 36 7 4) (.leaf 37 41 7 4))) (.node 52 (.node 47 (.leaf 42 47 7 4)
      (.leaf 48 52 8 4)) (.leaf 53 62 8 4)))),
    (8, 4, .node 20 (.node 16 (.node 14 (.leaf 12 14 4 1) (.leaf 15 16 5 1)) (.node 18 (.leaf 17
      18 5 1) (.leaf 19 20 5 1))) (.node 41 (.node 31 (.node 26 (.node 23 (.leaf 21 23 5 0)
      (.leaf 24 26 6 4)) (.node 29 (.node 28 (.node 27 (.leaf 27 27 6 4) (.leaf 28 28 6 4))
      (.leaf 29 29 6 4)) (.leaf 30 31 6 4))) (.node 36 (.leaf 32 36 7 4) (.leaf 37 41 7 4)))
      (.node 52 (.node 47 (.leaf 42 47 7 4) (.leaf 48 52 8 4)) (.leaf 53 62 8 4)))),
    (8, 5, .node 20 (.node 16 (.node 14 (.leaf 12 14 4 1) (.leaf 15 16 5 1)) (.leaf 17 20 5 1))
      (.node 41 (.node 31 (.node 26 (.leaf 21 26 6 0) (.node 29 (.leaf 27 29 6 4) (.leaf 30 31 6
      4))) (.node 36 (.leaf 32 36 7 4) (.leaf 37 41 7 4))) (.node 52 (.node 47 (.leaf 42 47 7 4)
      (.leaf 48 52 8 4)) (.leaf 53 62 8 4)))),
    (8, 6, .node 20 (.node 16 (.leaf 12 16 5 1) (.leaf 17 20 5 1)) (.node 41 (.node 31 (.node 26
      (.leaf 21 26 6 0) (.leaf 27 31 6 4)) (.node 36 (.leaf 32 36 7 4) (.leaf 37 41 7 4))) (.node
      52 (.node 47 (.leaf 42 47 7 4) (.leaf 48 52 8 4)) (.leaf 53 62 8 4)))),
    (8, 7, .node 20 (.leaf 12 20 5 1) (.node 41 (.node 31 (.leaf 21 31 6 0) (.leaf 32 41 7 4))
      (.node 52 (.node 47 (.leaf 42 47 7 4) (.leaf 48 52 8 4)) (.leaf 53 62 8 4)))),
    (8, 8, .node 20 (.leaf 12 20 5 1) (.node 41 (.node 31 (.leaf 21 31 6 0) (.leaf 32 41 7 4))
      (.node 52 (.leaf 42 52 8 4) (.leaf 53 62 8 4)))),
    (9, 0, .node 20 (.leaf 12 20 5 1) (.node 41 (.node 31 (.leaf 21 31 6 0) (.leaf 32 41 7 4))
      (.leaf 42 62 8 4))),
    (9, 1, .node 20 (.node 16 (.leaf 12 16 5 1) (.leaf 17 20 5 1)) (.node 41 (.node 31 (.leaf 21
      31 6 0) (.leaf 32 41 7 4)) (.leaf 42 62 8 5))),
    (9, 2, .node 20 (.node 16 (.node 14 (.leaf 12 14 4 1) (.leaf 15 16 5 1)) (.leaf 17 20 5 1))
      (.node 41 (.node 31 (.node 26 (.leaf 21 26 6 0) (.leaf 27 31 6 4)) (.leaf 32 41 7 4))
      (.node 52 (.leaf 42 52 8 4) (.leaf 53 62 8 4)))),
    (9, 3, .node 20 (.node 16 (.node 14 (.node 13 (.node 12 (.leaf 12 12 4 1) (.leaf 13 13 4 1))
      (.leaf 14 14 4 1)) (.leaf 15 16 5 1)) (.leaf 17 20 5 1)) (.node 41 (.node 31 (.node 26
      (.leaf 21 26 6 0) (.leaf 27 31 6 4)) (.leaf 32 41 7 4)) (.node 52 (.leaf 42 52 8 4) (.leaf
      53 62 8 4)))),
    (9, 4, .node 20 (.node 16 (.node 14 (.node 13 (.node 12 (.leaf 12 12 4 1) (.leaf 13 13 4 1))
      (.leaf 14 14 4 1)) (.leaf 15 16 5 1)) (.leaf 17 20 5 1)) (.node 41 (.node 31 (.node 26
      (.leaf 21 26 6 0) (.leaf 27 31 6 4)) (.leaf 32 41 7 5)) (.node 52 (.leaf 42 52 8 5) (.leaf
      53 62 8 4)))),
    (9, 5, .node 20 (.node 16 (.node 14 (.leaf 12 14 4 1) (.leaf 15 16 5 1)) (.leaf 17 20 5 1))
      (.node 41 (.node 31 (.node 26 (.leaf 21 26 6 0) (.leaf 27 31 6 4)) (.leaf 32 41 7 4))
      (.node 52 (.leaf 42 52 8 5) (.leaf 53 62 8 4)))),
    (9, 6, .node 20 (.node 16 (.leaf 12 16 5 1) (.leaf 17 20 5 1)) (.node 41 (.node 31 (.leaf 21
      31 6 0) (.leaf 32 41 7 4)) (.node 52 (.leaf 42 52 8 5) (.leaf 53 62 8 4)))),
    (9, 7, .node 20 (.leaf 12 20 5 1) (.node 41 (.node 31 (.leaf 21 31 6 0) (.leaf 32 41 7 4))
      (.node 52 (.leaf 42 52 8 4) (.leaf 53 62 8 4)))),
    (10, 0, .node 20 (.leaf 12 20 5 1) (.node 41 (.node 31 (.leaf 21 31 6 0) (.leaf 32 41 7 4))
      (.leaf 42 62 8 4))),
    (10, 1, .node 20 (.node 16 (.leaf 12 16 5 1) (.leaf 17 20 5 1)) (.node 41 (.node 31 (.leaf 21
      31 6 0) (.leaf 32 41 7 4)) (.leaf 42 62 8 4))),
    (10, 2, .node 20 (.node 16 (.node 14 (.node 13 (.node 12 (.leaf 12 12 4 1) (.leaf 13 13 4 1))
      (.leaf 14 14 4 1)) (.leaf 15 16 5 1)) (.leaf 17 20 5 1)) (.node 41 (.node 31 (.node 26
      (.leaf 21 26 6 0) (.leaf 27 31 6 4)) (.leaf 32 41 7 4)) (.leaf 42 62 8 4))),
    (10, 4, .node 20 (.node 16 (.node 14 (.node 13 (.node 12 (.leaf 12 12 4 1) (.leaf 13 13 4 1))
      (.leaf 14 14 4 1)) (.leaf 15 16 5 1)) (.leaf 17 20 5 1)) (.node 41 (.node 31 (.node 26
      (.leaf 21 26 6 0) (.leaf 27 31 6 4)) (.leaf 32 41 7 4)) (.node 52 (.leaf 42 52 8 4) (.leaf
      53 62 8 4)))),
    (10, 5, .node 20 (.node 16 (.leaf 12 16 5 1) (.leaf 17 20 5 1)) (.node 41 (.node 31 (.node 26
      (.leaf 21 26 6 0) (.leaf 27 31 6 4)) (.leaf 32 41 7 4)) (.node 52 (.leaf 42 52 8 4) (.leaf
      53 62 8 4)))),
    (10, 6, .node 20 (.leaf 12 20 5 1) (.node 41 (.node 31 (.node 26 (.leaf 21 26 6 0) (.leaf 27
      31 6 4)) (.leaf 32 41 7 4)) (.node 52 (.leaf 42 52 8 4) (.leaf 53 62 8 4)))),
    (11, 0, .node 20 (.leaf 12 20 5 1) (.node 41 (.node 31 (.leaf 21 31 6 0) (.leaf 32 41 7 4))
      (.leaf 42 62 8 4))),
    (11, 1, .node 20 (.node 16 (.node 14 (.leaf 12 14 4 1) (.leaf 15 16 5 1)) (.leaf 17 20 5 1))
      (.node 41 (.node 31 (.leaf 21 31 6 0) (.leaf 32 41 7 4)) (.leaf 42 62 8 4))),
    (11, 4, .node 20 (.node 16 (.node 14 (.leaf 12 14 4 1) (.leaf 15 16 5 1)) (.leaf 17 20 5 1))
      (.node 41 (.node 31 (.node 26 (.leaf 21 26 6 0) (.leaf 27 31 6 4)) (.leaf 32 41 7 4))
      (.leaf 42 62 8 5))),
    (11, 5, .node 20 (.node 16 (.leaf 12 16 5 1) (.leaf 17 20 5 1)) (.node 41 (.node 31 (.node 26
      (.leaf 21 26 6 0) (.leaf 27 31 6 4)) (.leaf 32 41 7 4)) (.node 52 (.leaf 42 52 8 4) (.leaf
      53 62 8 4)))),
    (12, 0, .node 20 (.leaf 12 20 5 1) (.node 41 (.node 31 (.leaf 21 31 6 0) (.leaf 32 41 7 4))
      (.leaf 42 62 8 4))),
    (12, 1, .node 20 (.node 16 (.node 14 (.leaf 12 14 4 1) (.leaf 15 16 5 1)) (.leaf 17 20 5 1))
      (.node 41 (.node 31 (.leaf 21 31 6 0) (.leaf 32 41 7 4)) (.leaf 42 62 8 4))),
    (12, 2, .node 20 (.node 16 (.node 14 (.node 13 (.node 12 (.leaf 12 12 4 1) (.leaf 13 13 4 1))
      (.leaf 14 14 4 1)) (.leaf 15 16 5 1)) (.leaf 17 20 5 1)) (.node 41 (.node 31 (.leaf 21 31 6
      0) (.leaf 32 41 7 4)) (.leaf 42 62 8 4))),
    (12, 3, .node 20 (.node 16 (.node 14 (.node 13 (.node 12 (.leaf 12 12 4 1) (.leaf 13 13 4 1))
      (.leaf 14 14 4 1)) (.leaf 15 16 5 1)) (.leaf 17 20 5 1)) (.node 41 (.node 31 (.node 26
      (.leaf 21 26 6 0) (.leaf 27 31 6 4)) (.leaf 32 41 7 4)) (.leaf 42 62 8 4))),
    (12, 4, .node 20 (.node 16 (.node 14 (.leaf 12 14 4 1) (.leaf 15 16 5 1)) (.leaf 17 20 5 1))
      (.node 41 (.node 31 (.node 26 (.leaf 21 26 6 0) (.leaf 27 31 6 4)) (.leaf 32 41 7 4))
      (.node 52 (.leaf 42 52 8 4) (.leaf 53 62 8 4)))),
    (13, 0, .node 20 (.leaf 12 20 5 1) (.node 41 (.node 31 (.leaf 21 31 6 0) (.leaf 32 41 7 4))
      (.leaf 42 62 8 4))),
    (13, 1, .node 20 (.node 16 (.leaf 12 16 5 1) (.leaf 17 20 5 1)) (.node 41 (.node 31 (.leaf 21
      31 6 0) (.leaf 32 41 7 4)) (.leaf 42 62 8 4))),
    (13, 2, .node 20 (.node 16 (.node 14 (.leaf 12 14 4 1) (.leaf 15 16 5 1)) (.leaf 17 20 5 1))
      (.node 41 (.node 31 (.node 26 (.leaf 21 26 6 0) (.leaf 27 31 6 4)) (.leaf 32 41 7 4))
      (.leaf 42 62 8 4))),
    (13, 3, .node 20 (.node 16 (.node 14 (.leaf 12 14 4 1) (.leaf 15 16 5 1)) (.leaf 17 20 5 1))
      (.node 41 (.node 31 (.node 26 (.leaf 21 26 6 0) (.leaf 27 31 6 4)) (.leaf 32 41 7 4))
      (.leaf 42 62 8 4))),
    (14, 0, .node 20 (.leaf 12 20 5 1) (.node 41 (.node 31 (.leaf 21 31 6 0) (.leaf 32 41 7 4))
      (.leaf 42 62 8 4))),
    (14, 1, .node 20 (.node 16 (.leaf 12 16 5 1) (.leaf 17 20 5 1)) (.node 41 (.node 31 (.leaf 21
      31 6 0) (.leaf 32 41 7 4)) (.leaf 42 62 8 4))),
    (14, 2, .node 20 (.node 16 (.leaf 12 16 5 1) (.leaf 17 20 5 1)) (.node 41 (.node 31 (.node 26
      (.leaf 21 26 6 0) (.leaf 27 31 6 4)) (.leaf 32 41 7 4)) (.leaf 42 62 8 4))),
    (15, 0, .node 20 (.leaf 12 20 5 1) (.node 41 (.node 31 (.leaf 21 31 6 0) (.leaf 32 41 7 4))
      (.leaf 42 62 8 4))),
    (15, 1, .node 20 (.leaf 12 20 5 1) (.node 41 (.node 31 (.leaf 21 31 6 0) (.leaf 32 41 7 4))
      (.leaf 42 62 8 4))),
    (16, 0, .node 20 (.leaf 12 20 5 1) (.node 41 (.node 31 (.leaf 21 31 6 0) (.leaf 32 41 7 4))
      (.leaf 42 62 8 4))) ]

private lemma k6Certs_valid : checkGridCert 32 5 21 108 12 62 k6Certs = true := rfl

private lemma k6Certs_covers : coversApproxGrid 5 8 16 k6Certs = true := rfl

private lemma approxTipCountSq_x6_val :
    approxTipCountSq 8 4 32 21 1024 5 32 5 0 0 1 = 108 := rfl

private lemma approxTipCountSq_x6_sub_lo_val :
    approxTipCountSq 8 4 32 (127580 * 127580) (1000000 * 1000000)
      127580 1000000 5 0 0 1 = 80 := rfl

private lemma approxTipCountSq_x6_sub_hi_val :
    approxTipCountSq 8 4 32 (127581 * 127581) (1000000 * 1000000)
      127581 1000000 5 0 0 1 = 80 := rfl

/-- Minimizing vertex $x_6 = f_{010}(z_2) = \mathrm{triPt}(1/4, 1/8) \in A_6 \cap S_{01}$ for
Table 1 ($k = 6$). -/
@[expose]
noncomputable def table1Point6 : EuclideanSpace ℝ (Fin 2) :=
  wordMap sierpinskiSim [0, 1, 0] (sierpinskiVertex 2)

/-- Minimizing radius $d_6 = \sqrt{21} / 32 \approx 0.143205$ for Table 1 ($k = 6$). -/
@[expose]
noncomputable def table1Radius6 : ℝ :=
  Real.sqrt 21 / 32

lemma table1Point6_eq_triPt :
    table1Point6 = triPt (((8 : ℕ) : ℝ) / (32 : ℕ)) (((4 : ℕ) : ℝ) / (32 : ℕ)) := by
  rw [table1Point6, f010_z2_eq_triPt]
  norm_num

lemma table1Radius6_sq :
    table1Radius6 ^ 2 = (21 : ℝ) / ((32 * 32 : ℕ) : ℝ) := by
  dsimp [table1Radius6]
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma table1Radius6_pos : 0 < table1Radius6 := by
  dsimp [table1Radius6]; positivity

lemma table1Radius6_bounds :
    (143205 / 1000000 : ℝ) ≤ table1Radius6 ∧ table1Radius6 ≤ (143206 / 1000000 : ℝ) := by
  have h1 : (4582575 / 1000000 : ℝ) ≤ Real.sqrt 21 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 21 ≤ (4582576 / 1000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  dsimp [table1Radius6]
  constructor <;> linarith

lemma table1Point6_mem_candidates :
    (table1Point6, table1Radius6) ∈ discreteCenteredCandidates 6 := by
  let y6 : EuclideanSpace ℝ (Fin 2) :=
    wordMap sierpinskiSim [0, 0, 1, 1, 1] (sierpinskiVertex 0)
  have hx6_approx : table1Point6 ∈ sierpinskiApproxSet 6 := by
    rw [sierpinskiApproxSet_eq_iUnion_wordMap (by norm_num : 1 ≤ 6), Set.mem_iUnion₂]
    refine ⟨[0, 1, 0, 2, 2], ?_, sierpinskiVertex 2, ⟨2, rfl⟩, ?_⟩
    · rw [mem_sierpinskiWordsFinset_iff]; rfl
    · rw [show ([0, 1, 0, 2, 2] : Word (Fin 3)) = [0, 1, 0] ++ [2, 2] from rfl,
        wordMap_append, Function.comp_apply]
      dsimp [table1Point6]
      simp only [sierpinskiSim_vertex_self]
  have hx6_cyl : table1Point6 ∈ sierpinskiCylinder [0, 1] := by
    refine ⟨sierpinskiSim 0 (sierpinskiVertex 2), ?_, rfl⟩
    exact image_sierpinskiSim_sierpinskiGasket_subset 0
      ⟨sierpinskiVertex 2, sierpinskiVertex_mem_sierpinskiGasket 2, rfl⟩
  have hy6_approx : y6 ∈ sierpinskiApproxSet 6 := by
    rw [sierpinskiApproxSet_eq_iUnion_wordMap (by norm_num : 1 ≤ 6), Set.mem_iUnion₂]
    refine ⟨[0, 0, 1, 1, 1], ?_, sierpinskiVertex 0, ⟨0, rfl⟩, rfl⟩
    rw [mem_sierpinskiWordsFinset_iff]; rfl
  have hy6_tri : y6 = triPt (7 / 32) 0 := by
    have hwc : wordCoord [0, 0, 1, 1, 1] = (7, 0) := rfl
    have hlen : ([0, 0, 1, 1, 1] : Word (Fin 3)).length = 5 := rfl
    change wordMap sierpinskiSim [0, 0, 1, 1, 1] (sierpinskiVertex 0) = triPt (7 / 32) 0
    rw [← triPt_zero_zero, wordMap_triPt, hwc, hlen]
    norm_num
  have hx6_tri : table1Point6 = triPt (8 / 32) (4 / 32) := by
    simpa using table1Point6_eq_triPt
  have hdist : dist y6 table1Point6 = table1Radius6 := by
    have hsq : dist y6 table1Point6 ^ 2 = table1Radius6 ^ 2 := by
      rw [hy6_tri, hx6_tri, dist_sq_triPt, table1Radius6_sq]
      norm_num
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq table1Radius6_pos.le] at h1
  have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  have hs3_hi : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := sqrt3_bounds.2
  have hr_bounds := table1Radius6_bounds
  classical
  simp only [discreteCenteredCandidates_def, Finset.mem_filter, Finset.mem_image,
    Finset.mem_product]
  refine ⟨⟨(table1Point6, y6), ⟨⟨hx6_approx, hx6_cyl⟩, hy6_approx⟩,
    Prod.ext rfl hdist⟩, ?_, ?_⟩
  · linarith
  · norm_num; linarith

lemma sierpinskiApproxMeasure_6_x6_ball :
    sierpinskiApproxMeasure 6 (Metric.closedBall table1Point6 table1Radius6) =
      ENNReal.ofReal ((108 : ℝ) * (1 / 3 : ℝ) ^ 6) := by
  rw [show (6 : ℕ) = 5 + 1 from rfl,
    sierpinskiApproxMeasure_eq_wordTipSum 5 Metric.isClosed_closedBall.measurableSet]
  have hle : table1Radius6 ≤ ((5 : ℕ) : ℝ) / (32 : ℕ) := by
    have := table1Radius6_bounds.2
    norm_num; linarith
  have hcnt := approxTipCountSq_eq_wordTipSum (cu := 8) (cv := 4) (cd := 32)
    (r := table1Radius6) (rSqN := 21) (rSqD := 1024) (rHiN := 5) (rHiD := 32)
    (by decide) (by decide) (by decide) table1Radius6_pos.le
    (by simpa using table1Radius6_sq) hle 5 []
  simp only [wordCoord_nil, List.length_nil, pow_zero] at hcnt
  rw [approxTipCountSq_x6_val, ← table1Point6_eq_triPt] at hcnt
  rw [← hcnt]
  norm_num

lemma table1Point6_inv_density_eq :
    ((closedBallDensity (sierpinskiApproxMeasure 6) sierpinskiDim
      table1Point6 table1Radius6)⁻¹).toReal =
      (27 / 4 : ℝ) * (Real.sqrt 21 / 16) ^ sierpinskiDim := by
  rw [inv_closedBallDensity_approx_eq_div_local (by decide : 1 ≤ 6) table1Point6
      table1Radius6_pos,
    sierpinskiApproxMeasure_6_x6_ball, ENNReal.toReal_ofReal (by positivity)]
  have h2d : 2 * table1Radius6 = Real.sqrt 21 / 16 := by
    dsimp [table1Radius6]; ring
  rw [h2d]
  ring

/-- Table 1 ($k = 6$) exact discrete approximation:
$C_6 = (27 / 4)(\sqrt{21} / 16)^s \approx 0.930364$. -/
theorem discreteCenteredApprox_6_eq :
    discreteCenteredApprox 6 = (27 / 4 : ℝ) * (Real.sqrt 21 / 16) ^ sierpinskiDim := by
  have hne := discreteCenteredCandidates_nonempty (k := 6) (by decide)
  have hub : discreteCenteredApprox 6 ≤ (27 / 4 : ℝ) * (Real.sqrt 21 / 16) ^ sierpinskiDim := by
    rw [discreteCenteredApprox_def, dite_eq_left_of_eq_true (eq_true hne),
      ← table1Point6_inv_density_eq]
    exact Finset.inf'_le _ table1Point6_mem_candidates
  have hlb : (27 / 4 : ℝ) * (Real.sqrt 21 / 16) ^ sierpinskiDim ≤ discreteCenteredApprox 6 := by
    rw [discreteCenteredApprox_def, dite_eq_left_of_eq_true (eq_true hne)]
    refine Finset.le_inf' hne _ fun cand hcand ↦ ?_
    classical
    simp only [discreteCenteredCandidates_def, Finset.mem_filter, Finset.mem_image,
      Finset.mem_product] at hcand
    rcases hcand with ⟨⟨⟨x, y⟩, ⟨⟨hxA, hx01⟩, hyA⟩, rfl⟩, hd_lo, hd_hi⟩
    dsimp only at hxA hx01 hyA hd_lo hd_hi ⊢
    obtain ⟨a, b, rfl, hgrid⟩ := mem_sierpinskiApproxSet_triPt_grid hxA
    obtain ⟨c, e, rfl, _⟩ := mem_sierpinskiApproxSet_triPt_grid hyA
    have hx01' : triPt ((a : ℝ) / 32) ((b : ℝ) / 32) ∈ sierpinskiCylinder [0, 1] := by
      simpa only [show (2 : ℝ) ^ (5 : ℕ) = 32 by norm_num] using hx01
    obtain ⟨ha8, hab16⟩ := sierpinskiCylinder_zero_one_triPt_bounds_m (m := 5) (by decide)
      (by simpa only [show (2 : ℝ) ^ (5 : ℕ) = 32 by norm_num] using hx01')
    norm_num only at ha8 hab16
    norm_num only at hxA hx01 ⊢
    let q := natTriSqDiff a b c e
    have hq_sq : dist (triPt ((c : ℝ) / 32) ((e : ℝ) / 32))
        (triPt ((a : ℝ) / 32) ((b : ℝ) / 32)) ^ 2 = (q : ℝ) / ((32 * 32 : ℕ) : ℝ) := by
      rw [dist_sq_triPt]
      have heq := natTriSqDiff_eq_real a b c e
      dsimp [q]
      have hdiv : (((c : ℝ) / 32 - (a : ℝ) / 32) ^ 2 +
            ((c : ℝ) / 32 - (a : ℝ) / 32) * ((e : ℝ) / 32 - (b : ℝ) / 32) +
            ((e : ℝ) / 32 - (b : ℝ) / 32) ^ 2) =
          (((c : ℝ) - a) ^ 2 + ((c : ℝ) - a) * ((e : ℝ) - b) + ((e : ℝ) - b) ^ 2) /
            ((32 * 32 : ℕ) : ℝ) := by
        norm_num; ring
      rw [hdiv, ← heq]
      norm_num
    have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
    have hs3_hi : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := sqrt3_bounds.2
    have hdist_lo : (17320508 / 160000000 : ℝ) <
        dist (triPt ((c : ℝ) / 32) ((e : ℝ) / 32)) (triPt ((a : ℝ) / 32) ((b : ℝ) / 32)) := by
      linarith
    have hdist_hi : dist (triPt ((c : ℝ) / 32) ((e : ℝ) / 32))
        (triPt ((a : ℝ) / 32) ((b : ℝ) / 32)) < (247757 / 1000000 : ℝ) := by
      norm_num at hd_hi; linarith
    have hsq_lo : (17320508 / 160000000 : ℝ) ^ 2 < (q : ℝ) / ((32 * 32 : ℕ) : ℝ) := by
      rw [← hq_sq]
      exact pow_lt_pow_left₀ hdist_lo (by positivity) (by decide)
    have hsq_hi : (q : ℝ) / ((32 * 32 : ℕ) : ℝ) < (247757 / 1000000 : ℝ) ^ 2 := by
      rw [← hq_sq]
      exact pow_lt_pow_left₀ hdist_hi dist_nonneg (by decide)
    have hq_lo_R : (11 : ℝ) < q := by norm_num at hsq_lo; linarith
    have hq_hi_R : (q : ℝ) < 63 := by norm_num at hsq_hi; linarith
    have hq_lo : 12 ≤ q := Nat.lt_of_lt_of_le (by decide) (by exact_mod_cast hq_lo_R : 11 < q)
    have hq_hi : q ≤ 62 := Nat.lt_succ_iff.mp (by exact_mod_cast hq_hi_R)
    obtain ⟨cert, hcert_mem⟩ := coversApproxGrid_spec k6Certs_covers ha8 hab16 hgrid
    have hcert_ok := checkGridCert_mem hcert_mem k6Certs_valid
    have hd_pos : 0 < dist (triPt ((c : ℝ) / 32) ((e : ℝ) / 32))
        (triPt ((a : ℝ) / 32) ((b : ℝ) / 32)) := by linarith
    have hsound := checkQCert_sound (by decide : 0 < 32) (by decide : 0 < 21)
      (by decide : 0 < 108) cert (by decide : 0 < 12) hq_lo hq_hi hcert_ok
      hd_pos table1Radius6_pos hq_sq table1Radius6_sq
    have hμ_eq : sierpinskiApproxMeasure 6
        (Metric.closedBall (triPt ((a : ℝ) / 32) ((b : ℝ) / 32))
          (dist (triPt ((c : ℝ) / 32) ((e : ℝ) / 32))
            (triPt ((a : ℝ) / 32) ((b : ℝ) / 32)))) =
        ENNReal.ofReal ((wordTipSum [] 5 (Metric.closedBall (triPt ((a : ℝ) / 32) ((b : ℝ) / 32))
          (dist (triPt ((c : ℝ) / 32) ((e : ℝ) / 32))
            (triPt ((a : ℝ) / 32) ((b : ℝ) / 32)))) : ℝ) * (1 / 3 : ℝ) ^ 6) := by
      rw [show (6 : ℕ) = 5 + 1 from rfl,
        sierpinskiApproxMeasure_eq_wordTipSum 5 Metric.isClosed_closedBall.measurableSet]
    have hμ_pos : 0 < sierpinskiApproxMeasure 6
        (Metric.closedBall (triPt ((a : ℝ) / 32) ((b : ℝ) / 32))
          (dist (triPt ((c : ℝ) / 32) ((e : ℝ) / 32))
            (triPt ((a : ℝ) / 32) ((b : ℝ) / 32)))) :=
      sierpinskiApproxMeasure_pos_of_mem_approxSet (by decide : 1 ≤ 6) hxA
        (Metric.mem_closedBall_self dist_nonneg)
    have hsum_pos : 0 < (wordTipSum [] 5 (Metric.closedBall (triPt ((a : ℝ) / 32) ((b : ℝ) / 32))
        (dist (triPt ((c : ℝ) / 32) ((e : ℝ) / 32))
          (triPt ((a : ℝ) / 32) ((b : ℝ) / 32)))) : ℝ) := by
      by_contra h0
      have hw0 : wordTipSum [] 5 (Metric.closedBall (triPt ((a : ℝ) / 32) ((b : ℝ) / 32))
          (dist (triPt ((c : ℝ) / 32) ((e : ℝ) / 32))
            (triPt ((a : ℝ) / 32) ((b : ℝ) / 32)))) = 0 := by
        have hnat : ((wordTipSum [] 5 (Metric.closedBall (triPt ((a : ℝ) / 32) ((b : ℝ) / 32))
            (dist (triPt ((c : ℝ) / 32) ((e : ℝ) / 32))
              (triPt ((a : ℝ) / 32) ((b : ℝ) / 32)))) : ℝ)) ≤ 0 := le_of_not_gt h0
        have : (wordTipSum [] 5 (Metric.closedBall (triPt ((a : ℝ) / 32) ((b : ℝ) / 32))
            (dist (triPt ((c : ℝ) / 32) ((e : ℝ) / 32))
              (triPt ((a : ℝ) / 32) ((b : ℝ) / 32)))) : ℕ) = 0 := by
          exact_mod_cast le_antisymm hnat (Nat.cast_nonneg _)
        exact this
      rw [hμ_eq, hw0] at hμ_pos
      simp at hμ_pos
    rw [inv_closedBallDensity_approx_eq_div_local (by decide : 1 ≤ 6) _ hd_pos, hμ_eq,
      ENNReal.toReal_ofReal (by positivity), le_div_iff₀ (by positivity)]
    have h2r : 2 * table1Radius6 = Real.sqrt 21 / 16 := by dsimp [table1Radius6]; ring
    rw [h2r] at hsound
    norm_num at hsound
    calc ((27 / 4 : ℝ) * (Real.sqrt 21 / 16) ^ sierpinskiDim) *
          ((wordTipSum [] 5 _ : ℝ) * (1 / 3 : ℝ) ^ 6)
        = (1 / 108 : ℝ) * ((wordTipSum [] 5 _ : ℝ) * (Real.sqrt 21 / 16) ^ sierpinskiDim) := by
          ring
      _ ≤ (1 / 108 : ℝ) * ((108 : ℝ) * (2 * dist (triPt ((c : ℝ) / 32) ((e : ℝ) / 32))
            (triPt ((a : ℝ) / 32) ((b : ℝ) / 32))) ^ sierpinskiDim) := by gcongr
      _ = (2 * dist (triPt ((c : ℝ) / 32) ((e : ℝ) / 32))
            (triPt ((a : ℝ) / 32) ((b : ℝ) / 32))) ^ sierpinskiDim := by ring
  exact le_antisymm hub hlb

lemma sqrt21_div_16_rpow_bounds :
    (9303636 / 10000000 : ℝ) * (4 / 27 : ℝ) ≤ (Real.sqrt 21 / 16) ^ sierpinskiDim ∧
      (Real.sqrt 21 / 16) ^ sierpinskiDim ≤ (9303637 / 10000000 : ℝ) * (4 / 27 : ℝ) := by
  have hx_pos : 0 < Real.sqrt 21 / 16 := by positivity
  have hx_lt1 : Real.sqrt 21 / 16 < 1 := by
    have := table1Radius6_bounds.2
    dsimp [table1Radius6] at this; linarith
  have hx_sq : (Real.sqrt 21 / 16) ^ 2 = (21 : ℝ) / 256 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hx_lb : (4582575 / 16000000 : ℝ) ≤ Real.sqrt 21 / 16 := by
    have h1 : (4582575 / 1000000 : ℝ) ≤ Real.sqrt 21 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  constructor
  · have h1 := Real.rpow_le_rpow_of_exponent_ge hx_pos hx_lt1.le sierpinskiDim_lt_24727_15601.le
    have hnat : natPowAux 37214544 15 15601 * (natPowAux 256 15 12363 * 16000000) ≤
        natPowAux 21 15 12363 * 4582575 * natPowAux 270000000 15 15601 := by decide
    rw [natPowAux_eq_pow _ 15 15601 (by decide), natPowAux_eq_pow _ 15 12363 (by decide),
      natPowAux_eq_pow _ 15 12363 (by decide), natPowAux_eq_pow _ 15 15601 (by decide)] at hnat
    have hR := (Nat.cast_le (α := ℝ)).mpr hnat
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
    have hpow : ((9303636 / 10000000 : ℝ) * (4 / 27 : ℝ)) ^ (15601 : ℕ) ≤
        (Real.sqrt 21 / 16) ^ (24727 : ℕ) := by
      have hev : (Real.sqrt 21 / 16) ^ (24727 : ℕ) =
          ((Real.sqrt 21 / 16) ^ 2) ^ (12363 : ℕ) * (Real.sqrt 21 / 16) := by
        rw [show (24727 : ℕ) = 2 * 12363 + 1 from rfl, pow_add, pow_mul, pow_one]
      have hq : ((9303636 / 10000000 : ℝ) * (4 / 27 : ℝ)) ^ (15601 : ℕ) ≤
          ((21 : ℝ) / 256) ^ (12363 : ℕ) * (4582575 / 16000000 : ℝ) := by
        rw [show (9303636 / 10000000 : ℝ) * (4 / 27 : ℝ) =
            (37214544 : ℝ) / 270000000 by norm_num,
          div_pow, div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        exact hR
      calc ((9303636 / 10000000 : ℝ) * (4 / 27 : ℝ)) ^ (15601 : ℕ)
          ≤ ((21 : ℝ) / 256) ^ (12363 : ℕ) * (4582575 / 16000000 : ℝ) := hq
        _ ≤ ((21 : ℝ) / 256) ^ (12363 : ℕ) * (Real.sqrt 21 / 16) := by gcongr
        _ = (Real.sqrt 21 / 16) ^ (24727 : ℕ) := by rw [hev, hx_sq]
    exact (rat_le_rpow_of_nat (by decide : 0 < 15601) hx_pos hpow).trans h1
  · have h1 := Real.rpow_le_rpow_of_exponent_ge hx_pos hx_lt1.le sierpinskiDim_gt_50508_31867.le
    have hnat : natPowAux 21 16 25254 * natPowAux 270000000 16 31867 ≤
        natPowAux 37214548 16 31867 * natPowAux 256 16 25254 := by decide
    rw [natPowAux_eq_pow _ 16 25254 (by decide), natPowAux_eq_pow _ 16 31867 (by decide),
      natPowAux_eq_pow _ 16 31867 (by decide), natPowAux_eq_pow _ 16 25254 (by decide)] at hnat
    have hR := (Nat.cast_le (α := ℝ)).mpr hnat
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
    have hpow : (Real.sqrt 21 / 16) ^ (50508 : ℕ) ≤
        ((9303637 / 10000000 : ℝ) * (4 / 27 : ℝ)) ^ (31867 : ℕ) := by
      have hev : (Real.sqrt 21 / 16) ^ (50508 : ℕ) = ((Real.sqrt 21 / 16) ^ 2) ^ (25254 : ℕ) := by
        rw [show (50508 : ℕ) = 2 * 25254 from rfl, pow_mul]
      rw [hev, hx_sq, show (9303637 / 10000000 : ℝ) * (4 / 27 : ℝ) =
          (37214548 : ℝ) / 270000000 by norm_num,
        div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      exact hR
    exact h1.trans (rpow_le_rat_of_nat hx_pos (by decide : 0 < 31867) (by positivity) hpow)

/-- Table 1 ($k = 6$) tight certified bounds on $C_6$:
$0.9303636 \le C_6 \le 0.9303637$ (in particular $0.930363 \le C_6 \le 0.930364$). -/
theorem discreteCenteredApprox_6_bounds :
    (9303636 / 10000000 : ℝ) ≤ discreteCenteredApprox 6 ∧
      discreteCenteredApprox 6 ≤ (9303637 / 10000000 : ℝ) := by
  rw [discreteCenteredApprox_6_eq]
  obtain ⟨hlo, hhi⟩ := sqrt21_div_16_rpow_bounds
  constructor <;> linarith

/-- Table 1 ($k = 6$) exact upper bound at the minimizing ball $B(x_6, d_6)$:
$C_6^{\sup} = (729 / 80)(\sqrt{21} / 16)^s \approx 1.255991$. -/
theorem discreteCenteredUpperBound_6_eq :
    discreteCenteredUpperBound 6 table1Point6 table1Radius6 =
      (729 / 80 : ℝ) * (Real.sqrt 21 / 16) ^ sierpinskiDim := by
  have h1 : (4582575 / 1000000 : ℝ) ≤ Real.sqrt 21 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 21 ≤ (4582576 / 1000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hr_lo : (((127580 : ℕ) : ℝ) / (1000000 : ℕ)) ≤ table1Radius6 - (1 / 2 : ℝ) ^ 6 := by
    dsimp [table1Radius6]; norm_num; linarith
  have hr_hi : table1Radius6 - (1 / 2 : ℝ) ^ 6 ≤ (((127581 : ℕ) : ℝ) / (1000000 : ℕ)) := by
    dsimp [table1Radius6]; norm_num; linarith
  have hmeas_lo : sierpinskiApproxMeasure 6
      (Metric.closedBall table1Point6 (((127580 : ℕ) : ℝ) / (1000000 : ℕ))) =
      ENNReal.ofReal ((80 : ℝ) * (1 / 3 : ℝ) ^ 6) := by
    rw [show (6 : ℕ) = 5 + 1 from rfl,
      sierpinskiApproxMeasure_eq_wordTipSum 5 Metric.isClosed_closedBall.measurableSet]
    have hcnt := approxTipCountSq_eq_wordTipSum (cu := 8) (cv := 4) (cd := 32)
      (r := (((127580 : ℕ) : ℝ) / (1000000 : ℕ))) (rSqN := 127580 * 127580)
      (rSqD := 1000000 * 1000000) (rHiN := 127580) (rHiD := 1000000)
      (by decide) (by decide) (by decide) (by positivity)
      (by push_cast; ring) le_rfl 5 []
    simp only [wordCoord_nil, List.length_nil, pow_zero] at hcnt
    rw [approxTipCountSq_x6_sub_lo_val, ← table1Point6_eq_triPt] at hcnt
    rw [← hcnt]
    norm_num
  have hmeas_hi : sierpinskiApproxMeasure 6
      (Metric.closedBall table1Point6 (((127581 : ℕ) : ℝ) / (1000000 : ℕ))) =
      ENNReal.ofReal ((80 : ℝ) * (1 / 3 : ℝ) ^ 6) := by
    rw [show (6 : ℕ) = 5 + 1 from rfl,
      sierpinskiApproxMeasure_eq_wordTipSum 5 Metric.isClosed_closedBall.measurableSet]
    have hcnt := approxTipCountSq_eq_wordTipSum (cu := 8) (cv := 4) (cd := 32)
      (r := (((127581 : ℕ) : ℝ) / (1000000 : ℕ))) (rSqN := 127581 * 127581)
      (rSqD := 1000000 * 1000000) (rHiN := 127581) (rHiD := 1000000)
      (by decide) (by decide) (by decide) (by positivity)
      (by push_cast; ring) le_rfl 5 []
    simp only [wordCoord_nil, List.length_nil, pow_zero] at hcnt
    rw [approxTipCountSq_x6_sub_hi_val, ← table1Point6_eq_triPt] at hcnt
    rw [← hcnt]
    norm_num
  have hmeas : sierpinskiApproxMeasure 6
      (Metric.closedBall table1Point6 (table1Radius6 - (1 / 2 : ℝ) ^ 6)) =
      ENNReal.ofReal ((80 : ℝ) * (1 / 3 : ℝ) ^ 6) :=
    le_antisymm
      ((measure_mono (Metric.closedBall_subset_closedBall hr_hi)).trans_eq hmeas_hi)
      (hmeas_lo.symm.trans_le (measure_mono (Metric.closedBall_subset_closedBall hr_lo)))
  rw [discreteCenteredUpperBound_def, hmeas, ENNReal.toReal_ofReal (by positivity),
    show 2 * table1Radius6 = Real.sqrt 21 / 16 by dsimp [table1Radius6]; ring]
  ring

/-- Table 1 ($k = 6$) certified bounds on $C_6^{\sup}$:
$1.255990 \le C_6^{\sup} \le 1.255991$. -/
theorem discreteCenteredUpperBound_6_bounds :
    (1255990 / 1000000 : ℝ) ≤ discreteCenteredUpperBound 6 table1Point6 table1Radius6 ∧
      discreteCenteredUpperBound 6 table1Point6 table1Radius6 ≤ (1255991 / 1000000 : ℝ) := by
  rw [discreteCenteredUpperBound_6_eq]
  obtain ⟨hlo, hhi⟩ := sqrt21_div_16_rpow_bounds
  constructor <;> linarith

/-- Table 1 ($k = 6$) certified bounds on $C_6^{\inf}$:
$0.622414 \le C_6^{\inf} \le 0.622415$. -/
theorem discreteCenteredLowerBound_6_bounds :
    (622414 / 1000000 : ℝ) ≤ discreteCenteredLowerBound 6 ∧
      discreteCenteredLowerBound 6 ≤ (622415 / 1000000 : ℝ) := by
  rw [discreteCenteredLowerBound_def, discreteCenteredScaleFactor_def,
    show (6 : ℕ) - 1 = 5 by rfl]
  have hs3_lo : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := sqrt3_bounds.1
  have hs3_hi : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := sqrt3_bounds.2
  have hbase_eq : 1 + (1 / 2 : ℝ) ^ 5 * (16 / Real.sqrt 3) =
      (1 + 1 / (2 * Real.sqrt 3)) := by ring
  rw [hbase_eq, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
  have hinv_eq : (1 + 1 / (2 * Real.sqrt 3))⁻¹ =
      (2 * Real.sqrt 3) / (2 * Real.sqrt 3 + 1) := by
    have : 0 < Real.sqrt 3 := by positivity
    field_simp
  rw [hinv_eq]
  have hbase_pos : 0 < (2 * Real.sqrt 3) / (2 * Real.sqrt 3 + 1) := by positivity
  have hbase_lt1 : (2 * Real.sqrt 3) / (2 * Real.sqrt 3 + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hbase_lo : (34641016 / 44641016 : ℝ) ≤ (2 * Real.sqrt 3) / (2 * Real.sqrt 3 + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hbase_hi : (2 * Real.sqrt 3) / (2 * Real.sqrt 3 + 1) ≤ (34641018 / 44641018 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hK_lo : (66900099 / 100000000 : ℝ) ≤
      ((2 * Real.sqrt 3) / (2 * Real.sqrt 3 + 1)) ^ sierpinskiDim := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_lt1.le
      sierpinskiDim_lt_24727_15601.le
    have h2 : (34641016 / 44641016 : ℝ) ^ (24727 / 15601 : ℝ) ≤
        ((2 * Real.sqrt 3) / (2 * Real.sqrt 3 + 1)) ^ (24727 / 15601 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hbase_lo (by positivity)
    have hnat : natPowAux 66900099 15 15601 * natPowAux 44641016 15 24727 ≤
        natPowAux 34641016 15 24727 * natPowAux 100000000 15 15601 := by decide
    rw [natPowAux_eq_pow _ 15 15601 (by decide), natPowAux_eq_pow _ 15 24727 (by decide),
      natPowAux_eq_pow _ 15 24727 (by decide), natPowAux_eq_pow _ 15 15601 (by decide)] at hnat
    have hR := (Nat.cast_le (α := ℝ)).mpr hnat
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
    have hpow : (66900099 / 100000000 : ℝ) ^ (15601 : ℕ) ≤
        (34641016 / 44641016 : ℝ) ^ (24727 : ℕ) := by
      rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      exact hR
    exact (rat_le_rpow_of_nat (by decide : 0 < 15601) (by positivity) hpow).trans (h2.trans h1)
  have hK_hi : ((2 * Real.sqrt 3) / (2 * Real.sqrt 3 + 1)) ^ sierpinskiDim ≤
      (66900101 / 100000000 : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_lt1.le
      sierpinskiDim_gt_50508_31867.le
    have h2 : ((2 * Real.sqrt 3) / (2 * Real.sqrt 3 + 1)) ^ (50508 / 31867 : ℝ) ≤
        (34641018 / 44641018 : ℝ) ^ (50508 / 31867 : ℝ) :=
      Real.rpow_le_rpow hbase_pos.le hbase_hi (by positivity)
    have hnat : natPowAux 34641018 16 50508 * natPowAux 100000000 16 31867 ≤
        natPowAux 66900101 16 31867 * natPowAux 44641018 16 50508 := by decide
    rw [natPowAux_eq_pow _ 16 50508 (by decide), natPowAux_eq_pow _ 16 31867 (by decide),
      natPowAux_eq_pow _ 16 31867 (by decide), natPowAux_eq_pow _ 16 50508 (by decide)] at hnat
    have hR := (Nat.cast_le (α := ℝ)).mpr hnat
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
    have hpow : (34641018 / 44641018 : ℝ) ^ (50508 : ℕ) ≤
        (66900101 / 100000000 : ℝ) ^ (31867 : ℕ) := by
      rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      exact hR
    exact h1.trans (h2.trans (rpow_le_rat_of_nat (by positivity) (by decide : 0 < 31867)
      (by positivity) hpow))
  obtain ⟨hC_lo, hC_hi⟩ := discreteCenteredApprox_6_bounds
  constructor
  · calc (622414 / 1000000 : ℝ)
        ≤ (66900099 / 100000000 : ℝ) * (9303636 / 10000000 : ℝ) := by norm_num
      _ ≤ ((2 * Real.sqrt 3) / (2 * Real.sqrt 3 + 1)) ^ sierpinskiDim *
            discreteCenteredApprox 6 :=
          mul_le_mul hK_lo hC_lo (by positivity) (by positivity)
  · calc ((2 * Real.sqrt 3) / (2 * Real.sqrt 3 + 1)) ^ sierpinskiDim * discreteCenteredApprox 6
        ≤ (66900101 / 100000000 : ℝ) * (9303637 / 10000000 : ℝ) :=
          mul_le_mul hK_hi hC_hi (by positivity) (by positivity)
      _ ≤ (622415 / 1000000 : ℝ) := by norm_num

/-- Theorem 10 instantiated at Table 1's $k = 6$ minimizer $(x_6, d_6)$:
$0.622414 \le C_6^{\inf} \le C^s(S) \le C_6^{\sup} \le 1.255991$. -/
theorem table1_k6_theorem10 :
    discreteCenteredLowerBound 6 ≤
        (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ∧
      (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
        discreteCenteredUpperBound 6 table1Point6 table1Radius6 :=
  discreteCentered_bounds (k := 6) (by decide) table1Point6_mem_candidates
    (table1Point6_inv_density_eq.trans discreteCenteredApprox_6_eq.symm)

end Table1K6

end Papers.arxiv_2301_08298
