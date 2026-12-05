module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagub N. Aliyev, "Geometric Properties of
   Planar and Spherical Interception Curves", arXiv:2305.07873 (v1),
   https://arxiv.org/abs/2305.07873, DOI: https://doi.org/10.3390/axioms12070704. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07873.PlanarGeometry
public import Papers.arxiv_2305_07873.PlanarTheorems

/-!
# Limiting Recovery of Theorems 1 and 2 from Lemma 3 (Section 4)

Formalization of the limiting derivation of Theorems 1 and 2 from Lemma 3 in Section 4 of
Yagub N. Aliyev, *Geometric Properties of Planar and Spherical Interception Curves*
(`arXiv:2305.07873v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `Papers.«arxiv-2305.07873».theorems1_and_2_from_lemma3_limit` — constructs sequences
  `q_1, q_2 → q = y / x` satisfying all hypotheses of `lemma3_part1`, `lemma3_part2`, and
  `lemma3_part3`, invokes all three parts at every index `n`, establishes segment, angle, and
  circumcircle limits, and deduces Theorem 1 (parts 1–4) and the Theorem 2 circle-radius equality.
-/

open scoped EuclideanGeometry Real
open Filter Topology Set

public section

namespace Papers.arxiv_2305_07873

private noncomputable def limitSlopeQ₂ (x y m : ℝ) (n : ℕ) : ℝ :=
  y / x + (1 - x) * (m - y / x) / ((n : ℝ) + 4)

private noncomputable def limitSlopeQ₁ (x y m : ℝ) (n : ℕ) : ℝ :=
  m - (m - y / x) ^ 2 / (m - limitSlopeQ₂ x y m n)

private noncomputable abbrev lAbsc (u m : ℝ) (f : ℕ → ℝ) (n : ℕ) := lemma3Abscissa u m (f n)

private noncomputable abbrev lPtP (u m : ℝ) (f : ℕ → ℝ) (n : ℕ) :=
  planePt (lAbsc u m f n) (f n * lAbsc u m f n)

private noncomputable abbrev lA₁ (x y m : ℝ) (n : ℕ) := lAbsc (y - m * x) m (limitSlopeQ₁ x y m) n
private noncomputable abbrev lA₂ (x y m : ℝ) (n : ℕ) := lAbsc (y - m * x) m (limitSlopeQ₂ x y m) n
private noncomputable abbrev lP₁ (x y m : ℝ) (n : ℕ) := lPtP (y - m * x) m (limitSlopeQ₁ x y m) n
private noncomputable abbrev lP₂ (x y m : ℝ) (n : ℕ) := lPtP (y - m * x) m (limitSlopeQ₂ x y m) n
private noncomputable abbrev lQ₁ (x y m : ℝ) (n : ℕ) := planePt 1 (limitSlopeQ₁ x y m n)
private noncomputable abbrev lQ₂ (x y m : ℝ) (n : ℕ) := planePt 1 (limitSlopeQ₂ x y m n)

private lemma tendsto_planePt {α : Type*} {l : Filter α} {f g : α → ℝ} {a b : ℝ}
    (hf : Tendsto f l (nhds a)) (hg : Tendsto g l (nhds b)) :
    Tendsto (fun n ↦ planePt (f n) (g n)) l (nhds (planePt a b)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h0 : Tendsto (fun n ↦ Real.sqrt ((f n - a) ^ 2 + (g n - b) ^ 2)) l
      (nhds (Real.sqrt ((a - a) ^ 2 + (b - b) ^ 2))) :=
    (((hf.sub tendsto_const_nhds).pow 2).add ((hg.sub tendsto_const_nhds).pow 2)).sqrt
  rw [show Real.sqrt ((a - a) ^ 2 + (b - b) ^ 2) = 0 by norm_num] at h0
  exact h0.congr (fun n ↦ (dist_planePt _ _ _ _).symm)

private lemma tendsto_sin_angle {f g h : ℕ → EuclideanSpace ℝ (Fin 2)}
    {a b c : EuclideanSpace ℝ (Fin 2)}
    (hf : Tendsto f atTop (nhds a)) (hg : Tendsto g atTop (nhds b))
    (hh : Tendsto h atTop (nhds c)) (hab : a ≠ b) (hcb : c ≠ b) :
    Tendsto (fun n ↦ Real.sin (∠ (f n) (g n) (h n))) atTop (nhds (Real.sin (∠ a b c))) := by
  have h1 := hf.sub hg; have h2 := hh.sub hg
  have hcos : Tendsto (fun n ↦ Real.cos (∠ (f n) (g n) (h n))) atTop (nhds (Real.cos (∠ a b c))) :=
    by simp only [EuclideanGeometry.angle, InnerProductGeometry.cos_angle]
       exact (h1.inner h2).div (h1.norm.mul h2.norm) (mul_ne_zero
         (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hab))
         (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hcb)))
  have hsin : ∀ p q r : EuclideanSpace ℝ (Fin 2),
      Real.sin (∠ p q r) = Real.sqrt (1 - Real.cos (∠ p q r) ^ 2) := fun p q r ↦ by
    rw [← show Real.sin (∠ p q r) ^ 2 = 1 - Real.cos (∠ p q r) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (∠ p q r)], Real.sqrt_sq
      (Real.sin_nonneg_of_nonneg_of_le_pi (EuclideanGeometry.angle_nonneg _ _ _)
        (EuclideanGeometry.angle_le_pi _ _ _))]
  simp_rw [hsin]; exact ((tendsto_const_nhds (x := (1 : ℝ))).sub (hcos.pow 2)).sqrt

private lemma tendsto_mul4_sq {f₁ f₂ g₁ g₂ : ℕ → ℝ} {a b : ℝ}
    (hf₁ : Tendsto f₁ atTop (nhds a)) (hf₂ : Tendsto f₂ atTop (nhds a))
    (hg₁ : Tendsto g₁ atTop (nhds b)) (hg₂ : Tendsto g₂ atTop (nhds b)) :
    Tendsto (fun n ↦ f₁ n * f₂ n * g₁ n * g₂ n) atTop (nhds ((a * b) ^ 2)) := by
  have h := ((hf₁.mul hf₂).mul hg₁).mul hg₂; rwa [show a * a * b * b = (a * b) ^ 2 by ring] at h

private lemma dist_planePt_sq_eq {x₁ y₁ x₂ y₂ r : ℝ}
    (h : dist (planePt x₁ y₁) (planePt x₂ y₂) = r) :
    (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = r ^ 2 := by
  rw [dist_planePt] at h; have hsq := congrArg (· ^ 2) h; rwa [Real.sq_sqrt (by positivity)] at hsq

private lemma ode_slope_gap_pos {x y m : ℝ} (hx0 : 0 < x)
    (hode : SatisfiesCartesianInterceptionODE x y m) :
    0 < m * x - y ∧ 0 < m - y / x ∧
      (m - y / x) ^ 2 = (-(y - m * x)) * Real.sqrt (1 + m ^ 2) := by
  rw [SatisfiesCartesianInterceptionODE_def] at hode
  have hpxy : 0 < m * x - y := by rw [← hode]; positivity
  have hmq : 0 < m - y / x := by rw [sub_pos, div_lt_iff₀ hx0]; linarith
  exact ⟨hpxy, hmq, by rw [show m - y / x = (m * x - y) / x by field_simp [hx0.ne'],
    show -(y - m * x) = m * x - y by ring, ← hode]; field_simp [hx0.ne']⟩

private lemma limitSlope_tendsto {x y m : ℝ} (hx0 : 0 < x)
    (hode : SatisfiesCartesianInterceptionODE x y m) :
    Tendsto (limitSlopeQ₁ x y m) atTop (nhds (y / x)) ∧
    Tendsto (limitSlopeQ₂ x y m) atTop (nhds (y / x)) := by
  obtain ⟨_, hmq_pos, _⟩ := ode_slope_gap_pos hx0 hode
  have hq₂ : Tendsto (limitSlopeQ₂ x y m) atTop (nhds (y / x)) := by
    have hδ : Tendsto (fun n : ℕ ↦ (1 - x) * (m - y / x) / ((n : ℝ) + 4)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 4 tendsto_natCast_atTop_atTop)
    have hsum : Tendsto (limitSlopeQ₂ x y m) atTop (nhds (y / x + 0)) := tendsto_const_nhds.add hδ
    rwa [add_zero] at hsum
  have hq₁ : Tendsto (limitSlopeQ₁ x y m) atTop (nhds (y / x)) := by
    have hsub : Tendsto (limitSlopeQ₁ x y m) atTop (nhds (m - (m - y / x) ^ 2 / (m - y / x))) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div (tendsto_const_nhds.sub hq₂) hmq_pos.ne')
    rwa [show m - (m - y / x) ^ 2 / (m - y / x) = y / x by field_simp [hmq_pos.ne']; ring] at hsub
  exact ⟨hq₁, hq₂⟩

private lemma limitSlope_seq_data {x y m : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hode : SatisfiesCartesianInterceptionODE x y m) {f : ℕ → ℝ}
    (hf : Tendsto f atTop (nhds (y / x))) :
    Tendsto (lAbsc (y - m * x) m f) atTop (nhds x) ∧
    Tendsto (lPtP (y - m * x) m f) atTop (nhds (planePt x y)) ∧
    Tendsto (fun n ↦ planePt 1 (f n)) atTop (nhds (planarRayQ x y)) ∧
    Tendsto (fun n ↦ Real.sin (∠ (planePt 1 (f n)) (lPtP (y - m * x) m f n)
        (planarTangentT x y m))) atTop
      (nhds (Real.sin (∠ (planarRayQ x y) (planePt x y) (planarTangentT x y m)))) ∧
    Tendsto (fun n ↦ Real.sin (∠ (planarTangentT x y m) (planePt 1 (f n))
        (lPtP (y - m * x) m f n))) atTop
      (nhds (Real.sin (∠ (planarTangentT x y m) (planarRayQ x y) (planePt x y)))) := by
  obtain ⟨hpxy, hmq_pos, _⟩ := ode_slope_gap_pos hx0 hode
  have hxf : Tendsto (lAbsc (y - m * x) m f) atTop (nhds x) := by
    have hlim : Tendsto (fun n ↦ -(y - m * x) / (m - f n)) atTop
        (nhds (-(y - m * x) / (m - y / x))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub hf) hmq_pos.ne'
    rw [show -(y - m * x) / (m - y / x) = x by field_simp [hx0.ne', hpxy.ne']; ring] at hlim
    exact hlim.congr (fun n ↦ (lemma3Abscissa_def _ _ _).symm)
  have hPf : Tendsto (lPtP (y - m * x) m f) atTop (nhds (planePt x y)) := by
    have h := tendsto_planePt hxf (hf.mul hxf); rwa [div_mul_cancel₀ y hx0.ne'] at h
  have hQf := tendsto_planePt (tendsto_const_nhds (x := (1 : ℝ))) hf
  have hQP : planarRayQ x y ≠ planePt x y := fun h ↦ by
    have h0 : (1 : ℝ) = x := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; linarith
  have hTP : planarTangentT x y m ≠ planePt x y := fun h ↦ by
    have h0 : (1 : ℝ) = x := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; linarith
  have hTQ : planarTangentT x y m ≠ planarRayQ x y := fun h ↦ by
    have h1 : y + (1 - x) * m = y / x := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    have hpos : 0 < (1 - x) * (m * x - y) / x := by positivity
    rw [show (1 - x) * (m * x - y) / x = y + (1 - x) * m - y / x by
      field_simp [hx0.ne']; ring] at hpos; linarith
  exact ⟨hxf, hPf, hQf,
    tendsto_sin_angle hQf hPf (tendsto_const_nhds (x := planarTangentT x y m)) hQP hTP,
    tendsto_sin_angle (tendsto_const_nhds (x := planarTangentT x y m)) hQf hPf hTQ hQP.symm⟩

private lemma limitSlope_bounds {x y m : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hode : SatisfiesCartesianInterceptionODE x y m) (n : ℕ) :
    limitSlopeQ₁ x y m n < limitSlopeQ₂ x y m n ∧ limitSlopeQ₂ x y m n < m ∧
    -(y - m * x) < m - limitSlopeQ₂ x y m n ∧
    dist (lP₁ x y m n) (lP₂ x y m n) = dist (lQ₁ x y m n) (lQ₂ x y m n) := by
  obtain ⟨hpxy, hmq_pos, hmq_sq⟩ := ode_slope_gap_pos hx0 hode
  set q := y / x; set δ := (1 - x) * (m - q) / ((n : ℝ) + 4)
  have hδ_pos : 0 < δ := div_pos (mul_pos (sub_pos.mpr hx1) hmq_pos) (by positivity)
  have hδ_lt : δ < (1 - x) * (m - q) :=
    div_lt_self (mul_pos (sub_pos.mpr hx1) hmq_pos) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hmq₂_pos : 0 < m - limitSlopeQ₂ x y m n := by change 0 < m - (q + δ); nlinarith
  have hq₁_lt_q : limitSlopeQ₁ x y m n < q := by
    change m - (m - q) ^ 2 / (m - (q + δ)) < q; rw [sub_lt_iff_lt_add]
    have h2 : m - q < (m - q) ^ 2 / (m - (q + δ)) := by
      rw [lt_div_iff₀ (show 0 < m - (q + δ) from hmq₂_pos)]; nlinarith
    linarith
  have hq₁₂ : limitSlopeQ₁ x y m n < limitSlopeQ₂ x y m n := by
    change limitSlopeQ₁ x y m n < q + δ; linarith
  have hq₂m : limitSlopeQ₂ x y m n < m := by change q + δ < m; nlinarith
  have hum : -(y - m * x) < m - limitSlopeQ₂ x y m n := by
    change -(y - m * x) < m - (q + δ)
    rw [show y - m * x = (q - m) * x by dsimp [q]; field_simp [hx0.ne']]; nlinarith
  have hrel : -(y - m * x) * Real.sqrt (1 + m ^ 2) =
      (m - limitSlopeQ₁ x y m n) * (m - limitSlopeQ₂ x y m n) := by
    rw [show m - limitSlopeQ₁ x y m n = (m - q) ^ 2 / (m - limitSlopeQ₂ x y m n) from by
      change m - (m - (m - q) ^ 2 / (m - limitSlopeQ₂ x y m n)) = _; ring,
      div_mul_cancel₀ _ hmq₂_pos.ne', hmq_sq]
  exact ⟨hq₁₂, hq₂m, hum, (lemma3_chord_eq_iff hq₁₂ (by linarith) hq₂m).mpr hrel⟩

private lemma circumcircle_Q_eq {q₁ q₂ : ℝ} (hq : q₁ < q₂)
    {C : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    (hO : origin2 ∈ C) (hQ₁ : planePt 1 q₁ ∈ C) (hQ₂ : planePt 1 q₂ ∈ C) :
    C.center = planePt ((1 - q₁ * q₂) / 2) ((q₁ + q₂) / 2) ∧
    C.radius = Real.sqrt ((1 + q₁ ^ 2) * (1 + q₂ ^ 2)) / 2 := by
  rw [EuclideanGeometry.mem_sphere] at hO hQ₁ hQ₂
  have hR_nn : 0 ≤ C.radius := hO ▸ dist_nonneg
  set xQ := C.center 0; set yQ := C.center 1
  have hC_eq : C.center = planePt xQ yQ := by ext i; fin_cases i <;> rfl
  rw [hC_eq] at hO hQ₁ hQ₂; rw [origin2_def] at hO
  have hO_sq : xQ ^ 2 + yQ ^ 2 = C.radius ^ 2 := by have h := dist_planePt_sq_eq hO; linarith
  have hQ₁_sq := dist_planePt_sq_eq hQ₁; have hQ₂_sq := dist_planePt_sq_eq hQ₂
  have hyQ : yQ = (q₁ + q₂) / 2 := by
    have h2y := mul_left_cancel₀ (sub_pos.mpr hq).ne'
      (by linarith : (q₂ - q₁) * (2 * yQ) = (q₂ - q₁) * (q₁ + q₂)); linarith
  have hxQ : xQ = (1 - q₁ * q₂) / 2 := by
    have h2x : 2 * xQ + 2 * q₁ * yQ = 1 + q₁ ^ 2 := (by linarith); rw [hyQ] at h2x; linarith
  exact ⟨by rw [hC_eq, hxQ, hyQ], (sq_eq_sq₀ hR_nn (by positivity)).mp (by
    rw [← hO_sq, hxQ, hyQ, div_pow, div_pow, div_pow, Real.sq_sqrt (by positivity)]; ring)⟩

private lemma circumcircle_P_center_eq {q₁ q₂ u m : ℝ}
    (hq : q₁ < q₂) (hu : u < 0) (hm : q₂ < m)
    {C : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))} (hO : origin2 ∈ C)
    (hP₁ : planePt (lemma3Abscissa u m q₁) (q₁ * lemma3Abscissa u m q₁) ∈ C)
    (hP₂ : planePt (lemma3Abscissa u m q₂) (q₂ * lemma3Abscissa u m q₂) ∈ C) :
    C.center = planePt
      ((-u) * (m * (1 - q₁ * q₂) - (q₁ + q₂)) / (2 * (m - q₁) * (m - q₂)))
      ((-u) * (m * (q₁ + q₂) + 1 - q₁ * q₂) / (2 * (m - q₁) * (m - q₂))) := by
  have hmq₁ : 0 < m - q₁ := by linarith
  have hmq₂ : 0 < m - q₂ := by linarith
  set x₁ := lemma3Abscissa u m q₁; set x₂ := lemma3Abscissa u m q₂
  have hx₁_pos : 0 < x₁ := by dsimp [x₁]; rw [lemma3Abscissa_def]; exact div_pos (by linarith) hmq₁
  have hx₂_pos : 0 < x₂ := by dsimp [x₂]; rw [lemma3Abscissa_def]; exact div_pos (by linarith) hmq₂
  rw [EuclideanGeometry.mem_sphere] at hO hP₁ hP₂
  set xP := C.center 0; set yP := C.center 1
  have hC_eq : C.center = planePt xP yP := by ext i; fin_cases i <;> rfl
  rw [hC_eq] at hO hP₁ hP₂; rw [origin2_def] at hO
  have hO_sq : xP ^ 2 + yP ^ 2 = C.radius ^ 2 := by have h := dist_planePt_sq_eq hO; linarith
  have hP₁_sq := dist_planePt_sq_eq hP₁; have hP₂_sq := dist_planePt_sq_eq hP₂
  have hlin₁ := mul_left_cancel₀ hx₁_pos.ne' (by linarith :
    x₁ * (2 * xP + 2 * q₁ * yP) = x₁ * (x₁ * (1 + q₁ ^ 2)))
  have hlin₂ := mul_left_cancel₀ hx₂_pos.ne' (by linarith :
    x₂ * (2 * xP + 2 * q₂ * yP) = x₂ * (x₂ * (1 + q₂ ^ 2)))
  set cxP := (-u) * (m * (1 - q₁ * q₂) - (q₁ + q₂)) / (2 * (m - q₁) * (m - q₂))
  set cyP := (-u) * (m * (q₁ + q₂) + 1 - q₁ * q₂) / (2 * (m - q₁) * (m - q₂))
  have hclin₁ : 2 * cxP + 2 * q₁ * cyP = x₁ * (1 + q₁ ^ 2) := by
    dsimp [cxP, cyP, x₁]; rw [lemma3Abscissa_def]; field_simp [hmq₁.ne', hmq₂.ne']; ring
  have hclin₂ : 2 * cxP + 2 * q₂ * cyP = x₂ * (1 + q₂ ^ 2) := by
    dsimp [cxP, cyP, x₂]; rw [lemma3Abscissa_def]; field_simp [hmq₁.ne', hmq₂.ne']; ring
  have hyP : yP = cyP := sub_eq_zero.mp ((mul_eq_zero.mp (show 2 * (q₂ - q₁) * (yP - cyP) = 0 by
    linarith)).resolve_left (mul_ne_zero two_ne_zero (sub_pos.mpr hq).ne'))
  have hxP : xP = cxP := by
    have h2x : 2 * (xP - cxP) = 0 := by rw [hyP] at hlin₁; linarith
    linarith
  rw [hC_eq, hxP, hyP]

private lemma limitSlope_circumcircles {x y m : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hode : SatisfiesCartesianInterceptionODE x y m) :
    ∃ C_P C_Q : ℕ → EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
      (∀ n : ℕ, origin2 ∈ C_P n ∧ lP₁ x y m n ∈ C_P n ∧ lP₂ x y m n ∈ C_P n ∧
        origin2 ∈ C_Q n ∧ lQ₁ x y m n ∈ C_Q n ∧ lQ₂ x y m n ∈ C_Q n ∧
        (C_P n).radius = (C_Q n).radius) ∧
      Tendsto (fun n ↦ (C_P n).radius) atTop (nhds (tangentCircleP x y m).radius) ∧
      Tendsto (fun n ↦ (C_Q n).radius) atTop (nhds (tangentCircleQ x y).radius) ∧
      Tendsto (fun n ↦ (C_P n).center) atTop (nhds (tangentCircleP x y m).center) ∧
      Tendsto (fun n ↦ (C_Q n).center) atTop (nhds (tangentCircleQ x y).center) ∧
      (tangentCircleP x y m).radius = (tangentCircleQ x y).radius := by
  obtain ⟨hpxy, hmq_pos, _⟩ := ode_slope_gap_pos hx0 hode
  obtain ⟨hq₁_lim, hq₂_lim⟩ := limitSlope_tendsto hx0 hode
  have hbd := limitSlope_bounds hx0 hx1 hode
  have hlem2 := fun n ↦ lemma3_part2 (hbd n).1 (by linarith) (hbd n).2.1 (hbd n).2.2.2
  choose C_P C_Q hcirc using fun n ↦ (hlem2 n).2
  have hrad_eq_n : ∀ n : ℕ, (C_P n).radius = (C_Q n).radius := fun n ↦
    (hlem2 n).1 (C_P n) (C_Q n) (hcirc n).1 (hcirc n).2.1 (hcirc n).2.2.1
      (hcirc n).2.2.2.1 (hcirc n).2.2.2.2.1 (hcirc n).2.2.2.2.2
  have hCQ := fun n ↦ circumcircle_Q_eq (hbd n).1
    (hcirc n).2.2.2.1 (hcirc n).2.2.2.2.1 (hcirc n).2.2.2.2.2
  have hCQ_rad : Tendsto (fun n ↦ (C_Q n).radius) atTop (nhds (tangentCircleQ x y).radius) := by
    have ht := ((((tendsto_const_nhds (x := (1 : ℝ))).add (hq₁_lim.pow 2)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add (hq₂_lim.pow 2))).sqrt).div_const 2
    rw [show Real.sqrt ((1 + (y / x) ^ 2) * (1 + (y / x) ^ 2)) / 2 =
        (tangentCircleQ x y).radius by
      rw [tangentCircleQ_radius, Real.sqrt_mul_self (by positivity)]; field_simp [hx0.ne']] at ht
    exact ht.congr (fun n ↦ (hCQ n).2.symm)
  have hCP_rad : Tendsto (fun n ↦ (C_P n).radius) atTop (nhds (tangentCircleP x y m).radius) := by
    rw [tangentCircleP_radius, ← tangentCircleQ_radius]
    exact hCQ_rad.congr (fun n ↦ (hrad_eq_n n).symm)
  have hCQ_ctr : Tendsto (fun n ↦ (C_Q n).center) atTop (nhds (tangentCircleQ x y).center) := by
    have ht := tendsto_planePt
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (hq₁_lim.mul hq₂_lim)).div_const 2)
      ((hq₁_lim.add hq₂_lim).div_const 2)
    rw [show planePt ((1 - (y / x) * (y / x)) / 2) ((y / x + y / x) / 2) =
        (tangentCircleQ x y).center by
      rw [tangentCircleQ_center]; congr 1 <;> · field_simp [hx0.ne']; ring] at ht
    exact ht.congr (fun n ↦ (hCQ n).1.symm)
  have hCP_ctr : Tendsto (fun n ↦ (C_P n).center) atTop (nhds (tangentCircleP x y m).center) := by
    set u := y - m * x; set q := y / x
    have hden := ((tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_const_nhds (x := m) |>.sub hq₁_lim)).mul
      (tendsto_const_nhds (x := m) |>.sub hq₂_lim)
    have hden_ne : 2 * (m - q) * (m - q) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hmq_pos.ne') hmq_pos.ne'
    have ht := tendsto_planePt
      (((tendsto_const_nhds (x := -u)).mul (((tendsto_const_nhds (x := m)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hq₁_lim.mul hq₂_lim))).sub
        (hq₁_lim.add hq₂_lim))).div hden hden_ne)
      (((tendsto_const_nhds (x := -u)).mul ((((tendsto_const_nhds (x := m)).mul
        (hq₁_lim.add hq₂_lim)).add (tendsto_const_nhds (x := (1 : ℝ)))).sub
        (hq₁_lim.mul hq₂_lim))).div hden hden_ne)
    rw [show planePt ((-u) * (m * (1 - q * q) - (q + q)) / (2 * (m - q) * (m - q)))
        ((-u) * (m * (q + q) + 1 - q * q) / (2 * (m - q) * (m - q))) =
        (tangentCircleP x y m).center by
      change _ = planePt (x - (x ^ 2 + y ^ 2) * m / (2 * (m * x - y)))
        (y + (x ^ 2 + y ^ 2) / (2 * (m * x - y)))
      congr 1 <;> · dsimp [u, q]; field_simp [hx0.ne', hpxy.ne']; ring] at ht
    exact ht.congr (fun n ↦ (circumcircle_P_center_eq (hbd n).1 (by linarith) (hbd n).2.1
      (hcirc n).1 (hcirc n).2.1 (hcirc n).2.2.1).symm)
  exact ⟨C_P, C_Q, fun n ↦ ⟨(hcirc n).1, (hcirc n).2.1, (hcirc n).2.2.1,
    (hcirc n).2.2.2.1, (hcirc n).2.2.2.2.1, (hcirc n).2.2.2.2.2, hrad_eq_n n⟩,
    hCP_rad, hCQ_rad, hCP_ctr, hCQ_ctr,
    tendsto_nhds_unique (hCP_rad.congr (fun n ↦ hrad_eq_n n)) hCQ_rad⟩

private lemma limitSlope_lemma3_pointwise {x y m : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hode : SatisfiesCartesianInterceptionODE x y m) (n : ℕ) :
    dist origin2 (planarTangentU x y m) + dist (planarTangentT x y m) (lQ₂ x y m n) =
      dist (planarTangentU x y m) (lP₁ x y m n) ∧
    dist origin2 (planarTangentU x y m) + dist (planarTangentT x y m) (lQ₁ x y m n) =
      dist (planarTangentU x y m) (lP₂ x y m n) ∧
    lA₁ x y m n * lA₂ x y m n * dist (lP₁ x y m n) (planarTangentT x y m) *
      dist (lP₂ x y m n) (planarTangentT x y m) =
      dist (planarTangentT x y m) (lQ₁ x y m n) * dist (planarTangentT x y m) (lQ₂ x y m n) ∧
    (1 - lA₁ x y m n) * (1 - lA₂ x y m n) * dist (planarTangentU x y m) (lP₁ x y m n) *
      dist (planarTangentU x y m) (lP₂ x y m n) =
      dist (planarTangentT x y m) (lQ₁ x y m n) * dist (planarTangentT x y m) (lQ₂ x y m n) ∧
    Real.sin (∠ (lQ₁ x y m n) (lP₁ x y m n) (planarTangentT x y m)) *
      Real.sin (∠ (lQ₂ x y m n) (lP₂ x y m n) (planarTangentT x y m)) =
      dist origin2 (lP₁ x y m n) * dist origin2 (lP₂ x y m n) *
        Real.sin (∠ (planarTangentT x y m) (lQ₁ x y m n) (lP₁ x y m n)) ^ 2 *
        Real.sin (∠ (planarTangentT x y m) (lQ₂ x y m n) (lP₂ x y m n)) ^ 2 := by
  obtain ⟨hpxy, _, _⟩ := ode_slope_gap_pos hx0 hode
  obtain ⟨hq₁₂, hq₂m, hum, hchord⟩ := limitSlope_bounds hx0 hx1 hode n
  have hU_eq : planePt 0 (y - m * x) = planarTangentU x y m := congrArg (planePt 0) (by ring)
  have hT_eq : planePt 1 (y - m * x + m) = planarTangentT x y m := congrArg (planePt 1) (by ring)
  have h1 := lemma3_part1 hq₁₂ (by linarith) hq₂m hum hchord
  have h3 := lemma3_part3 hq₁₂ (by linarith) hq₂m hum hchord
  rw [hU_eq, hT_eq] at h1 h3; exact ⟨h1.1, h1.2, h3.1, h3.2.1, h3.2.2⟩

private lemma limitSlope_thm1_identities {x y m : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hode : SatisfiesCartesianInterceptionODE x y m) :
    dist (planarTangentU x y m) (planePt x y) =
      dist origin2 (planarTangentU x y m) + dist (planarTangentT x y m) (planarRayQ x y) ∧
    (1 - x) * dist (planarTangentU x y m) (planePt x y) =
      dist (planarTangentT x y m) (planarRayQ x y) ∧
    x * dist (planePt x y) (planarTangentT x y m) =
      dist (planarTangentT x y m) (planarRayQ x y) ∧
    Real.sin (∠ (planarRayQ x y) (planePt x y) (planarTangentT x y m)) =
      dist origin2 (planePt x y) *
        Real.sin (∠ (planarTangentT x y m) (planarRayQ x y) (planePt x y)) ^ 2 := by
  obtain ⟨hq₁, hq₂⟩ := limitSlope_tendsto hx0 hode
  obtain ⟨hx₁, hP₁, hQ₁, hsQP₁, hsTQ₁⟩ := limitSlope_seq_data hx0 hx1 hode hq₁
  obtain ⟨hx₂, hP₂, hQ₂, hsQP₂, hsTQ₂⟩ := limitSlope_seq_data hx0 hx1 hode hq₂
  have hpt := limitSlope_lemma3_pointwise hx0 hx1 hode
  have hUP₁ := (tendsto_const_nhds (x := planarTangentU x y m)).dist hP₁
  have hUP₂ := (tendsto_const_nhds (x := planarTangentU x y m)).dist hP₂
  have hTQ₁ := (tendsto_const_nhds (x := planarTangentT x y m)).dist hQ₁
  have hTQ₂ := (tendsto_const_nhds (x := planarTangentT x y m)).dist hQ₂
  have hTQ_sq : Tendsto (fun n ↦ dist (planarTangentT x y m) (lQ₁ x y m n) *
      dist (planarTangentT x y m) (lQ₂ x y m n)) atTop
      (nhds (dist (planarTangentT x y m) (planarRayQ x y) ^ 2)) := by rw [sq]; exact hTQ₁.mul hTQ₂
  refine ⟨tendsto_nhds_unique hUP₁ (((tendsto_const_nhds
      (x := dist origin2 (planarTangentU x y m))).add hTQ₂).congr (fun n ↦ (hpt n).1)),
    (sq_eq_sq₀ (mul_nonneg (sub_nonneg.mpr hx1.le) dist_nonneg) dist_nonneg).mp
      (tendsto_nhds_unique ((tendsto_mul4_sq ((tendsto_const_nhds (x := (1 : ℝ))).sub hx₁)
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hx₂) hUP₁ hUP₂).congr (fun n ↦ (hpt n).2.2.2.1))
        hTQ_sq),
    (sq_eq_sq₀ (mul_nonneg hx0.le dist_nonneg) dist_nonneg).mp (tendsto_nhds_unique
      ((tendsto_mul4_sq hx₁ hx₂ (hP₁.dist (tendsto_const_nhds (x := planarTangentT x y m)))
        (hP₂.dist (tendsto_const_nhds (x := planarTangentT x y m)))).congr (fun n ↦ (hpt n).2.2.1))
      hTQ_sq),
    (sq_eq_sq₀ (Real.sin_nonneg_of_nonneg_of_le_pi
        (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _))
        (by positivity)).mp (tendsto_nhds_unique ((show Tendsto (fun n ↦
          Real.sin (∠ (lQ₁ x y m n) (lP₁ x y m n) (planarTangentT x y m)) *
          Real.sin (∠ (lQ₂ x y m n) (lP₂ x y m n) (planarTangentT x y m))) atTop
          (nhds (Real.sin (∠ (planarRayQ x y) (planePt x y) (planarTangentT x y m)) ^ 2)) from by
          rw [sq]; exact hsQP₁.mul hsQP₂).congr (fun n ↦ (hpt n).2.2.2.2))
      (tendsto_mul4_sq ((tendsto_const_nhds (x := origin2)).dist hP₁)
        ((tendsto_const_nhds (x := origin2)).dist hP₂) (hsTQ₁.pow 2) (hsTQ₂.pow 2)))⟩

/-- **Limiting recovery of Theorems 1 and 2 from Lemma 3 (Section 4)**: At any point `(x, y)` on
the planar interception curve (`0 < x < 1`, `x^2 √(1 + m^2) = m x - y`), setting `q = y / x` and
`u = y - m x`, there exist sequences `q_1, q_2 → q` satisfying every hypothesis of `lemma3_part1`,
`lemma3_part2`, and `lemma3_part3`. Passing all Lemma 3 identities and circumcircles to the limit
recovers Theorem 1 (parts 1–4) and the Theorem 2 tangent-circle radius equality. -/
theorem theorems1_and_2_from_lemma3_limit {x y m : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hode : SatisfiesCartesianInterceptionODE x y m) :
    let q := y / x
    let u := y - m * x
    let P := planePt x y
    let Q := planarRayQ x y
    let U := planarTangentU x y m
    let T := planarTangentT x y m
    ∃ (q₁ q₂ : ℕ → ℝ),
      let x₁ : ℕ → ℝ := fun n ↦ lemma3Abscissa u m (q₁ n)
      let x₂ : ℕ → ℝ := fun n ↦ lemma3Abscissa u m (q₂ n)
      let P₁ : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ planePt (x₁ n) (q₁ n * x₁ n)
      let P₂ : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ planePt (x₂ n) (q₂ n * x₂ n)
      let Q₁ : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ planePt 1 (q₁ n)
      let Q₂ : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ planePt 1 (q₂ n)
      Tendsto q₁ atTop (nhds q) ∧ Tendsto q₂ atTop (nhds q) ∧
      Tendsto x₁ atTop (nhds x) ∧ Tendsto x₂ atTop (nhds x) ∧
      (∀ n : ℕ, q₁ n < q₂ n ∧ q₂ n < m ∧ -u < m - q₂ n ∧
        dist (P₁ n) (P₂ n) = dist (Q₁ n) (Q₂ n) ∧
        dist origin2 U + dist T (Q₂ n) = dist U (P₁ n) ∧
        dist origin2 U + dist T (Q₁ n) = dist U (P₂ n) ∧
        x₁ n * x₂ n * dist (P₁ n) T * dist (P₂ n) T = dist T (Q₁ n) * dist T (Q₂ n) ∧
        (1 - x₁ n) * (1 - x₂ n) * dist U (P₁ n) * dist U (P₂ n) =
          dist T (Q₁ n) * dist T (Q₂ n) ∧
        Real.sin (∠ (Q₁ n) (P₁ n) T) * Real.sin (∠ (Q₂ n) (P₂ n) T) =
          dist origin2 (P₁ n) * dist origin2 (P₂ n) *
            Real.sin (∠ T (Q₁ n) (P₁ n)) ^ 2 * Real.sin (∠ T (Q₂ n) (P₂ n)) ^ 2) ∧
      Tendsto (fun n ↦ dist U (P₁ n)) atTop (nhds (dist U P)) ∧
      Tendsto (fun n ↦ dist U (P₂ n)) atTop (nhds (dist U P)) ∧
      Tendsto (fun n ↦ dist T (Q₁ n)) atTop (nhds (dist T Q)) ∧
      Tendsto (fun n ↦ dist T (Q₂ n)) atTop (nhds (dist T Q)) ∧
      Tendsto (fun n ↦ dist (P₁ n) T) atTop (nhds (dist P T)) ∧
      Tendsto (fun n ↦ dist (P₂ n) T) atTop (nhds (dist P T)) ∧
      Tendsto (fun n ↦ Real.sin (∠ (Q₁ n) (P₁ n) T)) atTop (nhds (Real.sin (∠ Q P T))) ∧
      Tendsto (fun n ↦ Real.sin (∠ (Q₂ n) (P₂ n) T)) atTop (nhds (Real.sin (∠ Q P T))) ∧
      Tendsto (fun n ↦ Real.sin (∠ T (Q₁ n) (P₁ n))) atTop (nhds (Real.sin (∠ T Q P))) ∧
      Tendsto (fun n ↦ Real.sin (∠ T (Q₂ n) (P₂ n))) atTop (nhds (Real.sin (∠ T Q P))) ∧
      dist U P = dist origin2 U + dist T Q ∧ (1 - x) * dist U P = dist T Q ∧
      x * dist P T = dist T Q ∧ Real.sin (∠ Q P T) = dist origin2 P * Real.sin (∠ T Q P) ^ 2 ∧
      (∃ C_P C_Q : ℕ → EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
        (∀ n : ℕ, origin2 ∈ C_P n ∧ P₁ n ∈ C_P n ∧ P₂ n ∈ C_P n ∧
          origin2 ∈ C_Q n ∧ Q₁ n ∈ C_Q n ∧ Q₂ n ∈ C_Q n ∧ (C_P n).radius = (C_Q n).radius) ∧
        Tendsto (fun n ↦ (C_P n).radius) atTop (nhds (tangentCircleP x y m).radius) ∧
        Tendsto (fun n ↦ (C_Q n).radius) atTop (nhds (tangentCircleQ x y).radius) ∧
        Tendsto (fun n ↦ (C_P n).center) atTop (nhds (tangentCircleP x y m).center) ∧
        Tendsto (fun n ↦ (C_Q n).center) atTop (nhds (tangentCircleQ x y).center) ∧
        (tangentCircleP x y m).radius = (tangentCircleQ x y).radius) := by
  refine ⟨limitSlopeQ₁ x y m, limitSlopeQ₂ x y m, ?_⟩
  dsimp only
  obtain ⟨hq₁, hq₂⟩ := limitSlope_tendsto hx0 hode
  obtain ⟨hx₁, hP₁, hQ₁, hsQP₁, hsTQ₁⟩ := limitSlope_seq_data hx0 hx1 hode hq₁
  obtain ⟨hx₂, hP₂, hQ₂, hsQP₂, hsTQ₂⟩ := limitSlope_seq_data hx0 hx1 hode hq₂
  have hbd := limitSlope_bounds hx0 hx1 hode
  have hpt := limitSlope_lemma3_pointwise hx0 hx1 hode
  obtain ⟨ht1, ht2, ht3, ht4⟩ := limitSlope_thm1_identities hx0 hx1 hode
  exact ⟨hq₁, hq₂, hx₁, hx₂, fun n ↦ ⟨(hbd n).1, (hbd n).2.1, (hbd n).2.2.1, (hbd n).2.2.2,
    (hpt n).1, (hpt n).2.1, (hpt n).2.2.1, (hpt n).2.2.2.1, (hpt n).2.2.2.2⟩,
    tendsto_const_nhds.dist hP₁, tendsto_const_nhds.dist hP₂,
    tendsto_const_nhds.dist hQ₁, tendsto_const_nhds.dist hQ₂,
    hP₁.dist tendsto_const_nhds, hP₂.dist tendsto_const_nhds,
    hsQP₁, hsQP₂, hsTQ₁, hsTQ₂, ht1, ht2, ht3, ht4, limitSlope_circumcircles hx0 hx1 hode⟩

end Papers.arxiv_2305_07873
