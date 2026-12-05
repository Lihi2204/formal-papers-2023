module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil A. Ilyukhin,
   "The Fermat-Torricelli problem in normed spaces", arXiv:2304.00550 (v1),
   https://arxiv.org/abs/2304.00550. Original paper copyright (c) 2023 Daniil A. Ilyukhin,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2304_00550.DodecahedronNorm

/-!
# Signed Facet Normals and Linear Independence for `DodecahedronSpace`

Algebraic and polyhedral helper theory over $\mathbb{Z}[\varphi]$ (`Real.goldenRatio`)
for the twelve facet normals of `DodecahedronSpace`:

* **Signed facet normals (`SignedNormal`, `signedNormal`, `signedNormalDual`)**: indexing the
  twelve facets `Fin 6 × Bool` and antipodes.
* **Three-normal linear independence (`dodecahedronNormal_linearIndependent_of_ne`)**: non-vanishing
  of $3 \times 3$ facet-normal determinants via `Real.goldenRatio_irrational` and computable
  arithmetic in $\mathbb{Z}[\varphi]$.
* **Two-facet operator-norm lower bound (`one_lt_opNorm_signedNormalDual_add`)**: verification on
  the fourteen vertices/edge-midpoints (`testPt`) of the unit ball that any two non-antipodal
  facet functionals sum to operator norm strictly greater than `1`.
-/

public section

namespace Papers.arxiv_2304_00550

open NormedSpace

section DodecahedronSignedNormals

/-- Index of one of the twelve facets of `DodecahedronSpace` (`k : Fin 6` and sign `b : Bool`). -/
abbrev SignedNormal := Fin 6 × Bool

/-- Antipodal facet index `(e.1, !e.2)`. -/
def antipode (e : SignedNormal) : SignedNormal := (e.1, !e.2)

/-- Definitional expansion of `antipode`. -/
theorem antipode_def (e : SignedNormal) : antipode e = (e.1, !e.2) := by
  unfold antipode; rfl

/-- Signed facet normal functional on `DodecahedronSpace`. -/
noncomputable def signedNormal (e : SignedNormal) (x : DodecahedronSpace) : ℝ :=
  if e.2 then dodecahedronNormal e.1 x else -dodecahedronNormal e.1 x

/-- Continuous dual functional corresponding to a signed facet normal `e`. -/
noncomputable def signedNormalDual (e : SignedNormal) : StrongDual ℝ DodecahedronSpace :=
  if e.2 then dodecahedronNormalDual e.1 else -dodecahedronNormalDual e.1

theorem signedNormal_antipode (e : SignedNormal) (x : DodecahedronSpace) :
    signedNormal (antipode e) x = -signedNormal e x := by
  cases he : e.2 <;> simp [antipode, signedNormal, he]

@[simp] theorem signedNormalDual_apply (e : SignedNormal) (x : DodecahedronSpace) :
    signedNormalDual e x = signedNormal e x := by
  cases he : e.2 <;> simp [signedNormalDual, signedNormal, he]

theorem norm_signedNormalDual_le_one (e : SignedNormal) : ‖signedNormalDual e‖ ≤ 1 := by
  cases he : e.2 <;> simp [signedNormalDual, he, norm_dodecahedronNormalDual_le_one]

theorem signedNormal_le_norm (e : SignedNormal) (x : DodecahedronSpace) :
    signedNormal e x ≤ ‖x‖ := by
  cases he : e.2
  · simp only [signedNormal, he, Bool.false_eq_true, ↓reduceIte]
    exact (neg_le_abs _).trans (abs_dodecahedronNormal_le_norm e.1 x)
  · simp only [signedNormal, he, ↓reduceIte]
    exact (le_abs_self _).trans (abs_dodecahedronNormal_le_norm e.1 x)

theorem exists_signedNormal_eq_one_of_norm_eq_one {x : DodecahedronSpace} (hx : ‖x‖ = 1) :
    ∃ e : SignedNormal, signedNormal e x = 1 := by
  rw [norm_dodecahedronSpace_def] at hx
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin 6 ↦ |dodecahedronNormal j x|)
  rw [hx] at hk
  rcases le_total 0 (dodecahedronNormal k x) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hk
    exact ⟨(k, true), by simp [signedNormal, hk.symm]⟩
  · rw [abs_of_nonpos hneg] at hk
    exact ⟨(k, false), by simp [signedNormal, hk.symm]⟩

/-! #### Computable `ℤ × ℤ` arithmetic in `ℤ[Real.goldenRatio]` -/

/-- Element `p.1 + p.2 * Real.goldenRatio` of `ℤ[Real.goldenRatio]`. -/
abbrev ZPhi := ℤ × ℤ

/-- Real evaluation `p.1 + p.2 * Real.goldenRatio` of `p : ZPhi`. -/
noncomputable def evalPhi (p : ZPhi) : ℝ := (p.1 : ℝ) + (p.2 : ℝ) * Real.goldenRatio

/-- Definitional expansion of `evalPhi`. -/
theorem evalPhi_def (p : ZPhi) : evalPhi p = (p.1 : ℝ) + (p.2 : ℝ) * Real.goldenRatio := by
  unfold evalPhi; rfl

private lemma goldenRatio_gt_approx : (809 / 500 : ℝ) < Real.goldenRatio := by
  have h : (559 / 250 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 559 / 250)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  dsimp [Real.goldenRatio]
  linarith

private lemma goldenRatio_lt_approx : Real.goldenRatio < (1619 / 1000 : ℝ) := by
  have h : Real.sqrt 5 < (1119 / 500 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1119 / 500)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  dsimp [Real.goldenRatio]
  linarith

private lemma evalPhi_zero : evalPhi (0, 0) = 0 := by simp [evalPhi]

private def zphiAdd (p q : ZPhi) : ZPhi := (p.1 + q.1, p.2 + q.2)
private def zphiSub (p q : ZPhi) : ZPhi := (p.1 - q.1, p.2 - q.2)
private def zphiMul (p q : ZPhi) : ZPhi :=
  (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1 + p.2 * q.2)

@[simp] private lemma evalPhi_zphiAdd (p q : ZPhi) :
    evalPhi (zphiAdd p q) = evalPhi p + evalPhi q := by
  simp only [evalPhi, zphiAdd, Int.cast_add]; ring

@[simp] private lemma evalPhi_zphiSub (p q : ZPhi) :
    evalPhi (zphiSub p q) = evalPhi p - evalPhi q := by
  simp only [evalPhi, zphiSub, Int.cast_sub]; ring

@[simp] private lemma evalPhi_zphiMul (p q : ZPhi) :
    evalPhi (zphiMul p q) = evalPhi p * evalPhi q := by
  simp only [evalPhi, zphiMul, Int.cast_add, Int.cast_mul]
  calc (p.1 : ℝ) * q.1 + p.2 * q.2 + (p.1 * q.2 + p.2 * q.1 + p.2 * q.2) * Real.goldenRatio
      = (p.1 : ℝ) * q.1 + (p.1 * q.2 + p.2 * q.1) * Real.goldenRatio +
          (p.2 * q.2) * (Real.goldenRatio + 1) := by ring
    _ = (p.1 : ℝ) * q.1 + (p.1 * q.2 + p.2 * q.1) * Real.goldenRatio +
          (p.2 * q.2) * Real.goldenRatio ^ 2 := by rw [← Real.goldenRatio_sq]
    _ = (p.1 + p.2 * Real.goldenRatio) * (q.1 + q.2 * Real.goldenRatio) := by ring

theorem evalPhi_neg (p : ZPhi) : evalPhi (-p.1, -p.2) = -evalPhi p := by
  simp only [evalPhi, Int.cast_neg]; ring

private lemma evalPhi_eq_zero_iff (p : ZPhi) : evalPhi p = 0 ↔ p = (0, 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ evalPhi_zero⟩
  by_cases hb : p.2 = 0
  · exact Prod.ext (by simpa [evalPhi, hb] using h) hb
  · refine absurd ⟨-(p.1 : ℚ) / (p.2 : ℚ), ?_⟩ Real.goldenRatio_irrational
    have hbR : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
    simp only [evalPhi] at h
    push_cast
    rw [div_eq_iff hbR]
    linarith

private def exceedsOnePhi (p : ZPhi) : Bool :=
  decide
      ((1000 : ℤ) < 1000 * p.1 + if 0 ≤ p.2 then 1618 * p.2 else 1619 * p.2) ||
    decide
      ((1000 * p.1 + if 0 ≤ p.2 then 1619 * p.2 else 1618 * p.2) < (-1000 : ℤ))

private lemma one_lt_abs_evalPhi_of_exceedsOnePhi {p : ZPhi} (hp : exceedsOnePhi p = true) :
    1 < |evalPhi p| := by
  simp only [exceedsOnePhi, Bool.or_eq_true, decide_eq_true_eq] at hp
  rcases hp with hgt | hlt
  · refine lt_of_lt_of_le ?_ (le_abs_self _)
    have hgtR : (1000 : ℝ) < 1000 * (p.1 : ℝ) +
        (if 0 ≤ p.2 then (1618 : ℤ) * p.2 else (1619 : ℤ) * p.2 : ℤ) := by
      exact_mod_cast hgt
    split_ifs at hgtR with hp2
    · have hp2R : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp2
      push_cast at hgtR; unfold evalPhi; nlinarith [goldenRatio_gt_approx]
    · have hp2R : (p.2 : ℝ) < 0 := by exact_mod_cast not_le.mp hp2
      push_cast at hgtR; unfold evalPhi; nlinarith [goldenRatio_lt_approx]
  · refine lt_of_lt_of_le ?_ (neg_le_abs _)
    have hltR : (1000 * (p.1 : ℝ) +
        (if 0 ≤ p.2 then (1619 : ℤ) * p.2 else (1618 : ℤ) * p.2 : ℤ)) < -1000 := by
      exact_mod_cast hlt
    split_ifs at hltR with hp2
    · have hp2R : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp2
      push_cast at hltR; unfold evalPhi; nlinarith [goldenRatio_lt_approx]
    · have hp2R : (p.2 : ℝ) < 0 := by exact_mod_cast not_le.mp hp2
      push_cast at hltR; unfold evalPhi; nlinarith [goldenRatio_gt_approx]

/-! #### Linear independence of any three facet normals -/

/-- `ZPhi` coordinate coefficients of the `k`-th facet normal. -/
def normalCoeff (k : Fin 6) (c : Fin 3) : ZPhi :=
  match k, c with
  | 0, 1 => (1, 0) | 0, 2 => (0, 1)
  | 1, 1 => (-1, 0) | 1, 2 => (0, 1)
  | 2, 0 => (1, 0) | 2, 1 => (0, 1)
  | 3, 0 => (-1, 0) | 3, 1 => (0, 1)
  | 4, 0 => (0, 1) | 4, 2 => (1, 0)
  | 5, 0 => (0, 1) | 5, 2 => (-1, 0)
  | _, _ => (0, 0)

/-- Definitional expansion of `normalCoeff`. -/
theorem normalCoeff_def (k : Fin 6) (c : Fin 3) :
    normalCoeff k c =
      match k, c with
      | 0, 1 => (1, 0) | 0, 2 => (0, 1)
      | 1, 1 => (-1, 0) | 1, 2 => (0, 1)
      | 2, 0 => (1, 0) | 2, 1 => (0, 1)
      | 3, 0 => (-1, 0) | 3, 1 => (0, 1)
      | 4, 0 => (0, 1) | 4, 2 => (1, 0)
      | 5, 0 => (0, 1) | 5, 2 => (-1, 0)
      | _, _ => (0, 0) := by
  unfold normalCoeff; rfl

private lemma dodecahedronNormal_eq_sum_evalPhi (k : Fin 6) (x : DodecahedronSpace) :
    dodecahedronNormal k x =
      evalPhi (normalCoeff k 0) * x.toVec 0 +
      evalPhi (normalCoeff k 1) * x.toVec 1 +
      evalPhi (normalCoeff k 2) * x.toVec 2 := by
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      dodecahedronNormal_zero, dodecahedronNormal_one, dodecahedronNormal_two,
      dodecahedronNormal_three, dodecahedronNormal_four, dodecahedronNormal_five,
      normalCoeff, evalPhi, Int.cast_zero, Int.cast_one, Int.cast_neg,
      zero_mul, one_mul, neg_mul, zero_add, add_zero]
  ring

/-- `ZPhi` coordinate coefficients of a signed facet normal `e`. -/
def signedNormalCoeff (e : SignedNormal) (c : Fin 3) : ZPhi :=
  let p := normalCoeff e.1 c
  if e.2 then p else (-p.1, -p.2)

/-- Definitional expansion of `signedNormalCoeff`. -/
theorem signedNormalCoeff_def (e : SignedNormal) (c : Fin 3) :
    signedNormalCoeff e c =
      let p := normalCoeff e.1 c
      if e.2 then p else (-p.1, -p.2) := by
  unfold signedNormalCoeff; rfl

theorem signedNormal_eq_sum_evalPhi (e : SignedNormal) (x : DodecahedronSpace) :
    signedNormal e x =
      evalPhi (signedNormalCoeff e 0) * x.toVec 0 +
      evalPhi (signedNormalCoeff e 1) * x.toVec 1 +
      evalPhi (signedNormalCoeff e 2) * x.toVec 2 := by
  cases he : e.2 <;>
    simp only [signedNormal, signedNormalCoeff, he, ↓reduceIte, Bool.false_eq_true,
      dodecahedronNormal_eq_sum_evalPhi, evalPhi_neg]
  ring

private def det3ZPhi (k₁ k₂ k₃ : Fin 6) : ZPhi :=
  let a := normalCoeff k₁; let b := normalCoeff k₂; let c := normalCoeff k₃
  zphiAdd
    (zphiSub (zphiMul (a 0) (zphiSub (zphiMul (b 1) (c 2)) (zphiMul (b 2) (c 1))))
      (zphiMul (a 1) (zphiSub (zphiMul (b 0) (c 2)) (zphiMul (b 2) (c 0)))))
    (zphiMul (a 2) (zphiSub (zphiMul (b 0) (c 1)) (zphiMul (b 1) (c 0))))

private lemma det3ZPhi_ne_zero :
    ∀ k₁ k₂ k₃ : Fin 6, k₁ ≠ k₂ → k₁ ≠ k₃ → k₂ ≠ k₃ → det3ZPhi k₁ k₂ k₃ ≠ (0, 0) := by
  decide

/-- Real $3 \times 3$ determinant of three facet normals of `DodecahedronSpace`. -/
noncomputable def det3Real (k₁ k₂ k₃ : Fin 6) : ℝ :=
  evalPhi (normalCoeff k₁ 0) *
    (evalPhi (normalCoeff k₂ 1) * evalPhi (normalCoeff k₃ 2) -
      evalPhi (normalCoeff k₂ 2) * evalPhi (normalCoeff k₃ 1)) -
  evalPhi (normalCoeff k₁ 1) *
    (evalPhi (normalCoeff k₂ 0) * evalPhi (normalCoeff k₃ 2) -
      evalPhi (normalCoeff k₂ 2) * evalPhi (normalCoeff k₃ 0)) +
  evalPhi (normalCoeff k₁ 2) *
    (evalPhi (normalCoeff k₂ 0) * evalPhi (normalCoeff k₃ 1) -
      evalPhi (normalCoeff k₂ 1) * evalPhi (normalCoeff k₃ 0))

/-- Definitional expansion of `det3Real`. -/
theorem det3Real_def (k₁ k₂ k₃ : Fin 6) :
    det3Real k₁ k₂ k₃ =
      evalPhi (normalCoeff k₁ 0) *
        (evalPhi (normalCoeff k₂ 1) * evalPhi (normalCoeff k₃ 2) -
          evalPhi (normalCoeff k₂ 2) * evalPhi (normalCoeff k₃ 1)) -
      evalPhi (normalCoeff k₁ 1) *
        (evalPhi (normalCoeff k₂ 0) * evalPhi (normalCoeff k₃ 2) -
          evalPhi (normalCoeff k₂ 2) * evalPhi (normalCoeff k₃ 0)) +
      evalPhi (normalCoeff k₁ 2) *
        (evalPhi (normalCoeff k₂ 0) * evalPhi (normalCoeff k₃ 1) -
          evalPhi (normalCoeff k₂ 1) * evalPhi (normalCoeff k₃ 0)) := by
  unfold det3Real; rfl

theorem det3Real_ne_zero {k₁ k₂ k₃ : Fin 6}
    (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃) : det3Real k₁ k₂ k₃ ≠ 0 := by
  have hdet_ne : evalPhi (det3ZPhi k₁ k₂ k₃) ≠ 0 := by
    rw [ne_eq, evalPhi_eq_zero_iff]
    exact det3ZPhi_ne_zero k₁ k₂ k₃ h12 h13 h23
  have heq : evalPhi (det3ZPhi k₁ k₂ k₃) = det3Real k₁ k₂ k₃ := by
    dsimp only [det3ZPhi, det3Real]
    simp only [evalPhi_zphiAdd, evalPhi_zphiSub, evalPhi_zphiMul]
  rwa [heq] at hdet_ne

private lemma dodecahedronNormal_linearIndependent_of_ne {k₁ k₂ k₃ : Fin 6}
    (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃)
    {c₁ c₂ c₃ : ℝ}
    (hlin : c₁ • dodecahedronNormal k₁ + c₂ • dodecahedronNormal k₂ +
      c₃ • dodecahedronNormal k₃ = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have hcoord : ∀ j : Fin 3,
      c₁ * evalPhi (normalCoeff k₁ j) + c₂ * evalPhi (normalCoeff k₂ j) +
      c₃ * evalPhi (normalCoeff k₃ j) = 0 := by
    intro j
    have h := DFunLike.congr_fun hlin ⟨(Pi.single j (1 : ℝ) : Fin 3 → ℝ)⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
      dodecahedronNormal_eq_sum_evalPhi] at h
    match j with
    | 0 => simp at h; linarith
    | 1 => simp at h; linarith
    | 2 => simp at h; linarith
  have hdet := det3Real_ne_zero h12 h13 h23
  have hc1 : c₁ * det3Real k₁ k₂ k₃ = 0 := by
    dsimp [det3Real]
    linear_combination
      (evalPhi (normalCoeff k₂ 1) * evalPhi (normalCoeff k₃ 2) -
        evalPhi (normalCoeff k₂ 2) * evalPhi (normalCoeff k₃ 1)) * hcoord 0 -
      (evalPhi (normalCoeff k₂ 0) * evalPhi (normalCoeff k₃ 2) -
        evalPhi (normalCoeff k₂ 2) * evalPhi (normalCoeff k₃ 0)) * hcoord 1 +
      (evalPhi (normalCoeff k₂ 0) * evalPhi (normalCoeff k₃ 1) -
        evalPhi (normalCoeff k₂ 1) * evalPhi (normalCoeff k₃ 0)) * hcoord 2
  have hc2 : c₂ * det3Real k₁ k₂ k₃ = 0 := by
    dsimp [det3Real]
    linear_combination
      -(evalPhi (normalCoeff k₁ 1) * evalPhi (normalCoeff k₃ 2) -
        evalPhi (normalCoeff k₁ 2) * evalPhi (normalCoeff k₃ 1)) * hcoord 0 +
      (evalPhi (normalCoeff k₁ 0) * evalPhi (normalCoeff k₃ 2) -
        evalPhi (normalCoeff k₁ 2) * evalPhi (normalCoeff k₃ 0)) * hcoord 1 -
      (evalPhi (normalCoeff k₁ 0) * evalPhi (normalCoeff k₃ 1) -
        evalPhi (normalCoeff k₁ 1) * evalPhi (normalCoeff k₃ 0)) * hcoord 2
  have hc3 : c₃ * det3Real k₁ k₂ k₃ = 0 := by
    dsimp [det3Real]
    linear_combination
      (evalPhi (normalCoeff k₁ 1) * evalPhi (normalCoeff k₂ 2) -
        evalPhi (normalCoeff k₁ 2) * evalPhi (normalCoeff k₂ 1)) * hcoord 0 -
      (evalPhi (normalCoeff k₁ 0) * evalPhi (normalCoeff k₂ 2) -
        evalPhi (normalCoeff k₁ 2) * evalPhi (normalCoeff k₂ 0)) * hcoord 1 +
      (evalPhi (normalCoeff k₁ 0) * evalPhi (normalCoeff k₂ 1) -
        evalPhi (normalCoeff k₁ 1) * evalPhi (normalCoeff k₂ 0)) * hcoord 2
  exact ⟨(mul_eq_zero.mp hc1).resolve_right hdet,
    (mul_eq_zero.mp hc2).resolve_right hdet,
    (mul_eq_zero.mp hc3).resolve_right hdet⟩

private lemma exists_third_fin_six :
    ∀ k₁ k₂ : Fin 6, k₁ ≠ k₂ → ∃ k₃ : Fin 6, k₃ ≠ k₁ ∧ k₃ ≠ k₂ := by
  decide

private lemma dodecahedronNormal_linearIndependent_two {k₁ k₂ : Fin 6} (h12 : k₁ ≠ k₂)
    {c₁ c₂ : ℝ} (hlin : c₁ • dodecahedronNormal k₁ + c₂ • dodecahedronNormal k₂ = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  obtain ⟨k₃, hk₃⟩ := exists_third_fin_six k₁ k₂ h12
  have h := dodecahedronNormal_linearIndependent_of_ne (c₃ := 0) h12 hk₃.1.symm hk₃.2.symm
    (by simpa using hlin)
  exact ⟨h.1, h.2.1⟩

/-- Real sign `±1` associated with a boolean orientation `b`. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional expansion of `signVal`. -/
theorem signVal_def (b : Bool) : signVal b = if b then 1 else -1 := by
  unfold signVal; rfl

theorem signVal_ne_zero (b : Bool) : signVal b ≠ 0 := by
  cases b <;> norm_num [signVal]

private lemma signedNormal_eq_signVal_smul (e : SignedNormal) :
    (signedNormalDual e).toLinearMap = signVal e.2 • dodecahedronNormal e.1 :=
  LinearMap.ext fun x ↦ by cases he : e.2 <;> simp [signedNormalDual, signVal, he]

private lemma signedNormal_diff_ne_zero {e₁ e₂ : SignedNormal} (h12 : e₁.1 ≠ e₂.1) :
    (signedNormalDual e₁ - signedNormalDual e₂).toLinearMap ≠ 0 := by
  intro h0
  have hlin : signVal e₁.2 • dodecahedronNormal e₁.1 +
      (-signVal e₂.2) • dodecahedronNormal e₂.1 = 0 := by
    rw [← signedNormal_eq_signVal_smul, neg_smul, ← signedNormal_eq_signVal_smul, ← sub_eq_add_neg]
    exact h0
  exact signVal_ne_zero e₁.2 (dodecahedronNormal_linearIndependent_two h12 hlin).1

theorem finrank_ker_signedNormal_diff {e₁ e₂ : SignedNormal} (h12 : e₁.1 ≠ e₂.1) :
    Module.finrank ℝ
      (LinearMap.ker (signedNormalDual e₁ - signedNormalDual e₂).toLinearMap) = 2 := by
  let L := (signedNormalDual e₁ - signedNormalDual e₂).toLinearMap
  have hL_ne : L ≠ 0 := signedNormal_diff_ne_zero h12
  have hrange_ne : Module.finrank ℝ (LinearMap.range L) ≠ 0 := by
    intro h0
    have hbot : LinearMap.range L = ⊥ := Submodule.finrank_eq_zero.mp h0
    obtain ⟨x, hx⟩ : ∃ x, L x ≠ 0 := by
      by_contra hall; push Not at hall; exact hL_ne (LinearMap.ext hall)
    have hmem : L x ∈ (⊥ : Submodule ℝ ℝ) := hbot ▸ ⟨x, rfl⟩
    exact hx (by simpa using hmem)
  have hrange_le : Module.finrank ℝ (LinearMap.range L) ≤ 1 := by
    calc Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ ℝ := Submodule.finrank_le _
      _ = 1 := Module.finrank_self ℝ
  have hsum := LinearMap.finrank_range_add_finrank_ker L
  rw [finrank_dodecahedronSpace] at hsum
  have h1 : Module.finrank ℝ (LinearMap.range L) = 1 :=
    le_antisymm hrange_le (Nat.pos_of_ne_zero hrange_ne)
  dsimp only [L] at hsum h1
  linarith

private lemma exists_smul_eq_of_ker_le {L M : DodecahedronSpace →ₗ[ℝ] ℝ} (hL : L ≠ 0)
    (hle : LinearMap.ker L ≤ LinearMap.ker M) : ∃ c : ℝ, M = c • L := by
  obtain ⟨u, hu⟩ : ∃ u, L u ≠ 0 := by
    by_contra hall; push Not at hall; exact hL (LinearMap.ext hall)
  refine ⟨M u / L u, LinearMap.ext fun x ↦ ?_⟩
  have hmem : x - (L x / L u) • u ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu, sub_self]
  have hM := hle hmem
  rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hM
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [hM]; ring

theorem signedNormal_not_ker_le_ker_diff {e₁ e₂ e₃ : SignedNormal} (h12 : e₁.1 ≠ e₂.1) :
    ¬ (LinearMap.ker (signedNormalDual e₁ - signedNormalDual e₂).toLinearMap ≤
      LinearMap.ker (signedNormalDual e₃).toLinearMap) := by
  intro hle
  obtain ⟨c, hc⟩ := exists_smul_eq_of_ker_le (signedNormal_diff_ne_zero h12) hle
  have hlin : signVal e₃.2 • dodecahedronNormal e₃.1 -
      c • (signVal e₁.2 • dodecahedronNormal e₁.1 -
        signVal e₂.2 • dodecahedronNormal e₂.1) = 0 := by
    ext x
    have hx : (signedNormalDual e₃).toLinearMap x =
        (c • (signedNormalDual e₁ - signedNormalDual e₂).toLinearMap) x :=
      DFunLike.congr_fun hc x
    simp only [ContinuousLinearMap.toLinearMap_sub, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, signedNormal_eq_signVal_smul, smul_eq_mul] at hx ⊢
    linarith
  by_cases h31 : e₃.1 = e₁.1
  · have hlin' : (signVal e₃.2 - c * signVal e₁.2) • dodecahedronNormal e₁.1 +
        (c * signVal e₂.2) • dodecahedronNormal e₂.1 = 0 := by
      rw [← hlin, h31]; ext x; simp; ring
    have ⟨ha, hb⟩ := dodecahedronNormal_linearIndependent_two h12 hlin'
    have hc0 : c = 0 := (mul_eq_zero.mp hb).resolve_right (signVal_ne_zero e₂.2)
    rw [hc0, zero_mul, sub_zero] at ha
    exact signVal_ne_zero e₃.2 ha
  · by_cases h32 : e₃.1 = e₂.1
    · have hlin' : (-c * signVal e₁.2) • dodecahedronNormal e₁.1 +
          (signVal e₃.2 + c * signVal e₂.2) • dodecahedronNormal e₂.1 = 0 := by
        rw [← hlin, h32]; ext x; simp; ring
      have ⟨ha, hb⟩ := dodecahedronNormal_linearIndependent_two h12 hlin'
      have hc0 : c = 0 := neg_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right (signVal_ne_zero e₁.2))
      rw [hc0, zero_mul, add_zero] at hb
      exact signVal_ne_zero e₃.2 hb
    · have hlin' : (-c * signVal e₁.2) • dodecahedronNormal e₁.1 +
          (c * signVal e₂.2) • dodecahedronNormal e₂.1 +
          signVal e₃.2 • dodecahedronNormal e₃.1 = 0 := by
        rw [← hlin]; ext x; simp; ring
      exact signVal_ne_zero e₃.2
        (dodecahedronNormal_linearIndependent_of_ne h12 (Ne.symm h31) (Ne.symm h32) hlin').2.2

private def diffNormalCoeff (e₁ e₂ : SignedNormal) (c : Fin 3) : ZPhi :=
  zphiSub (signedNormalCoeff e₁ c) (signedNormalCoeff e₂ c)

private def diffCrossZero (a₁ a₂ b₁ b₂ : SignedNormal) : Bool :=
  let u := diffNormalCoeff a₁ a₂
  let v := diffNormalCoeff b₁ b₂
  decide
    (zphiSub (zphiMul (v 0) (u 1)) (zphiMul (v 1) (u 0)) = (0, 0) ∧
     zphiSub (zphiMul (v 0) (u 2)) (zphiMul (v 2) (u 0)) = (0, 0) ∧
     zphiSub (zphiMul (v 1) (u 2)) (zphiMul (v 2) (u 1)) = (0, 0))

/-- Euclidean inner product in `ℤ[Real.goldenRatio]` of two signed facet normals. -/
def dotZPhi (e₁ e₂ : SignedNormal) : ZPhi :=
  zphiAdd
    (zphiAdd (zphiMul (signedNormalCoeff e₁ 0) (signedNormalCoeff e₂ 0))
      (zphiMul (signedNormalCoeff e₁ 1) (signedNormalCoeff e₂ 1)))
    (zphiMul (signedNormalCoeff e₁ 2) (signedNormalCoeff e₂ 2))

/-- True unless `e₁, e₂` lie in the same coordinate block `{0,1}`, `{2,3}`, `{4,5}` with
opposite signs. -/
def notOppositeSameBlock (e₁ e₂ : SignedNormal) : Bool :=
  !((e₁.1.1 / 2 == e₂.1.1 / 2) && (e₁.2 != e₂.2))

/-- Definitional expansion of `notOppositeSameBlock`. -/
theorem notOppositeSameBlock_def (e₁ e₂ : SignedNormal) :
    notOppositeSameBlock e₁ e₂ = !((e₁.1.1 / 2 == e₂.1.1 / 2) && (e₁.2 != e₂.2)) := by
  unfold notOppositeSameBlock; rfl

/-- Existence of a third facet `e₄ ∉ {a₁, a₂}` forced to be active whenever `a₁` and `a₂` are
both active on the unit sphere (`n_{a₁} + φ n_{a₂} + n_{e₃} = φ n_{e₄}`). -/
def hasWitnessPair (a₁ a₂ : SignedNormal) : Bool :=
  decide
    (∃ e₃ e₄ : SignedNormal, e₄ ≠ a₁ ∧ e₄ ≠ a₂ ∧
      ∀ c : Fin 3,
        zphiAdd (zphiAdd (signedNormalCoeff a₁ c)
          (zphiMul (0, 1) (signedNormalCoeff a₂ c))) (signedNormalCoeff e₃ c) =
        zphiMul (0, 1) (signedNormalCoeff e₄ c))

theorem dotZPhi_eq_zero_one_or_witness :
    ∀ a₁ a₂ : SignedNormal,
      a₁.1 ≠ a₂.1 → notOppositeSameBlock a₁ a₂ = true →
      dotZPhi a₁ a₂ = (0, 1) ∨ hasWitnessPair a₁ a₂ = true := by
  decide

theorem exists_witness_of_hasWitnessPair {a₁ a₂ : SignedNormal}
    (hw : hasWitnessPair a₁ a₂ = true) :
    ∃ e₃ e₄ : SignedNormal, e₄ ≠ a₁ ∧ e₄ ≠ a₂ ∧
      ∀ x : DodecahedronSpace,
        signedNormal a₁ x + Real.goldenRatio * signedNormal a₂ x + signedNormal e₃ x =
        Real.goldenRatio * signedNormal e₄ x := by
  simp only [hasWitnessPair, decide_eq_true_eq] at hw
  obtain ⟨e₃, e₄, h41, h42, hc⟩ := hw
  refine ⟨e₃, e₄, h41, h42, fun x ↦ ?_⟩
  have h0 := congrArg evalPhi (hc 0)
  have h1 := congrArg evalPhi (hc 1)
  have h2 := congrArg evalPhi (hc 2)
  simp only [evalPhi_zphiAdd, evalPhi_zphiMul, show evalPhi (0, 1) = Real.goldenRatio by
    simp [evalPhi]] at h0 h1 h2
  simp only [signedNormal_eq_sum_evalPhi]
  linear_combination x.toVec 0 * h0 + x.toVec 1 * h1 + x.toVec 2 * h2

private lemma diffCrossZero_imp_mem :
    ∀ a₁ a₂ b₁ b₂ : SignedNormal,
      dotZPhi a₁ a₂ = (0, 1) → dotZPhi b₁ b₂ = (0, 1) →
      diffCrossZero a₁ a₂ b₁ b₂ = true →
      b₁.1 = a₁.1 ∨ b₁.1 = a₂.1 := by
  decide

private lemma diffNormal_eval_basis (e₁ e₂ : SignedNormal) (j : Fin 3) :
    (signedNormalDual e₁ - signedNormalDual e₂).toLinearMap
      ⟨(Pi.single j (1 : ℝ) : Fin 3 → ℝ)⟩ = evalPhi (diffNormalCoeff e₁ e₂ j) := by
  have hsub : (signedNormalDual e₁ - signedNormalDual e₂).toLinearMap
      ⟨(Pi.single j (1 : ℝ) : Fin 3 → ℝ)⟩ =
      signedNormal e₁ ⟨(Pi.single j (1 : ℝ) : Fin 3 → ℝ)⟩ -
      signedNormal e₂ ⟨(Pi.single j (1 : ℝ) : Fin 3 → ℝ)⟩ := by
    simp [signedNormalDual_apply]
  rw [hsub]
  simp only [signedNormal_eq_sum_evalPhi, diffNormalCoeff, evalPhi_zphiSub]
  match j with
  | 0 => simp
  | 1 => simp
  | 2 => simp

theorem signedNormal_eq_or_neg_on_ker_of_ker_eq {a₁ a₂ b₁ b₂ : SignedNormal}
    (ha : a₁.1 ≠ a₂.1)
    (hda : dotZPhi a₁ a₂ = (0, 1)) (hdb : dotZPhi b₁ b₂ = (0, 1))
    (hker : LinearMap.ker (signedNormalDual a₁ - signedNormalDual a₂).toLinearMap =
      LinearMap.ker (signedNormalDual b₁ - signedNormalDual b₂).toLinearMap) :
    (∀ x ∈ LinearMap.ker (signedNormalDual a₁ - signedNormalDual a₂).toLinearMap,
      signedNormal b₁ x = signedNormal a₁ x) ∨
    (∀ x ∈ LinearMap.ker (signedNormalDual a₁ - signedNormalDual a₂).toLinearMap,
      signedNormal b₁ x = -signedNormal a₁ x) := by
  obtain ⟨c, hc⟩ := exists_smul_eq_of_ker_le (signedNormal_diff_ne_zero ha) hker.le
  have hcoord : ∀ j : Fin 3,
      evalPhi (diffNormalCoeff b₁ b₂ j) = c * evalPhi (diffNormalCoeff a₁ a₂ j) := by
    intro j
    have h := DFunLike.congr_fun hc ⟨(Pi.single j (1 : ℝ) : Fin 3 → ℝ)⟩
    simp only [LinearMap.smul_apply, smul_eq_mul, diffNormal_eval_basis] at h
    exact h
  have hcross : diffCrossZero a₁ a₂ b₁ b₂ = true := by
    have hpair : ∀ j₁ j₂ : Fin 3,
        zphiSub (zphiMul (diffNormalCoeff b₁ b₂ j₁) (diffNormalCoeff a₁ a₂ j₂))
          (zphiMul (diffNormalCoeff b₁ b₂ j₂) (diffNormalCoeff a₁ a₂ j₁)) = (0, 0) := by
      intro j₁ j₂
      rw [← evalPhi_eq_zero_iff]
      simp only [evalPhi_zphiSub, evalPhi_zphiMul, hcoord]
      ring
    simp only [diffCrossZero, decide_eq_true_eq]
    exact ⟨hpair 0 1, hpair 0 2, hpair 1 2⟩
  have hmem1 : b₁.1 = a₁.1 ∨ b₁.1 = a₂.1 :=
    diffCrossZero_imp_mem a₁ a₂ b₁ b₂ hda hdb hcross
  rcases hmem1 with h1 | h1
  · cases hb1 : b₁.2 <;> cases ha1 : a₁.2 <;>
      [left; right; right; left] <;> intro x _ <;> simp [signedNormal, h1, hb1, ha1]
  · cases hb1 : b₁.2 <;> cases ha2 : a₂.2 <;>
      [left; right; right; left] <;> intro x hx <;>
      (rw [LinearMap.mem_ker] at hx;
       have hx' : signedNormal a₁ x - signedNormal a₂ x = 0 := by
         simpa [signedNormalDual_apply] using hx
       simp only [signedNormal, h1, hb1, ha2, Bool.false_eq_true, ↓reduceIte] at hx' ⊢;
       linarith)

/-! #### Two-facet exclusion via the 14 unit-ball vertices/edge-midpoints -/

private def testPtZPhi (m : Fin 14) (c : Fin 3) : ZPhi :=
  match m, c with
  | 0, 0 => (-1, 1) | 1, 0 => (1, -1)
  | 2, 1 => (-1, 1) | 3, 1 => (1, -1)
  | 4, 2 => (-1, 1) | 5, 2 => (1, -1)
  | 6, _ => (2, -1)
  | 7, 0 => (2, -1) | 7, 1 => (2, -1) | 7, 2 => (-2, 1)
  | 8, 0 => (2, -1) | 8, 1 => (-2, 1) | 8, 2 => (2, -1)
  | 9, 0 => (2, -1) | 9, 1 => (-2, 1) | 9, 2 => (-2, 1)
  | 10, 0 => (-2, 1) | 10, 1 => (2, -1) | 10, 2 => (2, -1)
  | 11, 0 => (-2, 1) | 11, 1 => (2, -1) | 11, 2 => (-2, 1)
  | 12, 0 => (-2, 1) | 12, 1 => (-2, 1) | 12, 2 => (2, -1)
  | 13, _ => (-2, 1)
  | _, _ => (0, 0)

private noncomputable def testPt (m : Fin 14) : DodecahedronSpace :=
  ⟨fun c ↦ evalPhi (testPtZPhi m c)⟩

private lemma evalPhi_neg_one_one : evalPhi (-1, 1) = Real.goldenRatio⁻¹ := by
  simp only [evalPhi, Int.cast_neg, Int.cast_one]
  rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]; ring

private lemma evalPhi_one_neg_one : evalPhi (1, -1) = -Real.goldenRatio⁻¹ := by
  simp only [evalPhi, Int.cast_one, Int.cast_neg]
  rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]; ring

private lemma evalPhi_two_neg_one : evalPhi (2, -1) = Real.goldenRatio⁻¹ ^ 2 := by
  simp only [evalPhi, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  rw [Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq, ← Real.one_sub_goldenConj]; ring

private lemma evalPhi_neg_two_one : evalPhi (-2, 1) = -(Real.goldenRatio⁻¹ ^ 2) := by
  simp only [evalPhi, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  rw [Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq, ← Real.one_sub_goldenConj]; ring

private lemma testPtAxis_cases :
    ∀ (m : Fin 6) (c : Fin 3),
      (m.1 / 2 = c.1 ∧ (testPtZPhi ⟨m.1, by omega⟩ c = (-1, 1) ∨
        testPtZPhi ⟨m.1, by omega⟩ c = (1, -1))) ∨
      (m.1 / 2 ≠ c.1 ∧ testPtZPhi ⟨m.1, by omega⟩ c = (0, 0)) := by
  decide

private lemma norm_testPt_axis (m : Fin 6) : ‖testPt ⟨m.1, by omega⟩‖ ≤ 1 := by
  rw [norm_dodecahedronSpace_le_one_iff]; intro k
  have hpsi_pos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr Real.goldenRatio_pos
  have hcoord : ∀ c : Fin 3,
      |(testPt ⟨m.1, by omega⟩).toVec c| ≤
        if m.1 / 2 = c.1 then Real.goldenRatio⁻¹ else 0 := by
    intro c
    rcases testPtAxis_cases m c with ⟨heq, h1 | h2⟩ | ⟨hne, h0⟩
    · simp only [testPt, heq, h1, ↓reduceIte, evalPhi_neg_one_one, abs_of_pos hpsi_pos, le_rfl]
    · simp only [testPt, heq, h2, ↓reduceIte, evalPhi_one_neg_one, abs_neg, abs_of_pos hpsi_pos,
        le_rfl]
    · simp only [testPt, hne, h0, ↓reduceIte, evalPhi_zero, abs_zero, le_rfl]
  have h0 := abs_le.mp (hcoord 0)
  have h1 := abs_le.mp (hcoord 1)
  have h2 := abs_le.mp (hcoord 2)
  have hg : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hpsi : 0 ≤ Real.goldenRatio⁻¹ := hpsi_pos.le
  have hpsi1 : Real.goldenRatio⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le
  have hprod : Real.goldenRatio * Real.goldenRatio⁻¹ = 1 :=
    mul_inv_cancel₀ Real.goldenRatio_ne_zero
  have hm6 := m.2
  have hdiv : m.1 / 2 = 0 ∨ m.1 / 2 = 1 ∨ m.1 / 2 = 2 := by omega
  rcases hdiv with hd | hd | hd <;>
    (simp only [hd, Fin.val_zero, Fin.val_one, Fin.val_two, zero_ne_one, Nat.one_ne_zero,
      Nat.reduceEqDiff, ↓reduceIte] at h0 h1 h2;
     fin_cases k <;>
       simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         dodecahedronNormal_zero, dodecahedronNormal_one, dodecahedronNormal_two,
         dodecahedronNormal_three, dodecahedronNormal_four, dodecahedronNormal_five] <;>
       (rw [abs_le]; constructor <;> nlinarith))

private lemma testPtCube_ZPhi_cases :
    ∀ (m : Fin 8) (c : Fin 3),
      testPtZPhi ⟨m.1 + 6, by omega⟩ c = (2, -1) ∨
        testPtZPhi ⟨m.1 + 6, by omega⟩ c = (-2, 1) := by
  decide

private lemma norm_testPt_cube (m : Fin 8) : ‖testPt ⟨m.1 + 6, by omega⟩‖ ≤ 1 := by
  rw [norm_dodecahedronSpace_le_one_iff]; intro k
  have hcoord : ∀ c : Fin 3,
      |(testPt ⟨m.1 + 6, by omega⟩).toVec c| ≤ Real.goldenRatio⁻¹ ^ 2 := by
    intro c
    rcases testPtCube_ZPhi_cases m c with h1 | h2
    · simp only [testPt, h1, evalPhi_two_neg_one, abs_of_nonneg (sq_nonneg Real.goldenRatio⁻¹),
        le_rfl]
    · simp only [testPt, h2, evalPhi_neg_two_one, abs_neg,
        abs_of_nonneg (sq_nonneg Real.goldenRatio⁻¹), le_rfl]
  have h0 := abs_le.mp (hcoord 0)
  have h1 := abs_le.mp (hcoord 1)
  have h2 := abs_le.mp (hcoord 2)
  have hg : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hsq : Real.goldenRatio⁻¹ ^ 2 + Real.goldenRatio * Real.goldenRatio⁻¹ ^ 2 = 1 := by
    rw [Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq, ← Real.one_sub_goldenConj]
    nlinarith [Real.goldenRatio_sq]
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      dodecahedronNormal_zero, dodecahedronNormal_one, dodecahedronNormal_two,
      dodecahedronNormal_three, dodecahedronNormal_four, dodecahedronNormal_five] <;>
    (calc |_| ≤ Real.goldenRatio⁻¹ ^ 2 + Real.goldenRatio * Real.goldenRatio⁻¹ ^ 2 := by
            rw [abs_le]; constructor <;> nlinarith
      _ = 1 := hsq)

private lemma norm_testPt_le_one (m : Fin 14) : ‖testPt m‖ ≤ 1 := by
  have hm14 := m.2
  by_cases hm : m.1 < 6
  · exact norm_testPt_axis ⟨m.1, hm⟩
  · have heq : m = ⟨(m.1 - 6) + 6, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]; exact norm_testPt_cube ⟨m.1 - 6, by omega⟩

private def pairDotZPhi (e₀ e₁ : SignedNormal) (m : Fin 14) : ZPhi :=
  zphiAdd
    (zphiAdd (zphiMul (zphiAdd (signedNormalCoeff e₀ 0) (signedNormalCoeff e₁ 0)) (testPtZPhi m 0))
      (zphiMul (zphiAdd (signedNormalCoeff e₀ 1) (signedNormalCoeff e₁ 1)) (testPtZPhi m 1)))
    (zphiMul (zphiAdd (signedNormalCoeff e₀ 2) (signedNormalCoeff e₁ 2)) (testPtZPhi m 2))

private lemma signedNormal_add_testPt_eq (e₀ e₁ : SignedNormal) (m : Fin 14) :
    signedNormal e₀ (testPt m) + signedNormal e₁ (testPt m) =
      evalPhi (pairDotZPhi e₀ e₁ m) := by
  dsimp only [pairDotZPhi]
  simp only [evalPhi_zphiAdd, evalPhi_zphiMul, signedNormal_eq_sum_evalPhi, testPt]
  ring

private lemma exists_testPt_exceeds_one :
    ∀ e₀ e₁ : SignedNormal, e₀.1 ≠ e₁.1 →
      ∃ m : Fin 14, exceedsOnePhi (pairDotZPhi e₀ e₁ m) = true := by
  decide

theorem one_lt_opNorm_signedNormalDual_add {e₀ e₁ : SignedNormal} (hne : e₀.1 ≠ e₁.1) :
    1 < ‖signedNormalDual e₀ + signedNormalDual e₁‖ := by
  obtain ⟨m, hm⟩ := exists_testPt_exceeds_one e₀ e₁ hne
  have h1 : 1 < |(signedNormalDual e₀ + signedNormalDual e₁) (testPt m)| := by
    rw [add_apply, signedNormalDual_apply, signedNormalDual_apply, signedNormal_add_testPt_eq]
    exact one_lt_abs_evalPhi_of_exceedsOnePhi hm
  calc 1 < |(signedNormalDual e₀ + signedNormalDual e₁) (testPt m)| := h1
    _ ≤ ‖signedNormalDual e₀ + signedNormalDual e₁‖ * ‖testPt m‖ :=
        (signedNormalDual e₀ + signedNormalDual e₁).le_opNorm (testPt m)
    _ ≤ ‖signedNormalDual e₀ + signedNormalDual e₁‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_testPt_le_one m) (norm_nonneg _)
    _ = ‖signedNormalDual e₀ + signedNormalDual e₁‖ := mul_one _

end DodecahedronSignedNormals

end Papers.arxiv_2304_00550
