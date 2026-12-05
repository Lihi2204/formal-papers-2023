module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kapovich, Bernhard Leeb, "Domains
   of discontinuity of Lorentzian affine group actions", arXiv:2301.03707,
   https://arxiv.org/abs/2301.03707. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03707.Frames

/-!
# Lorentzian Signature of $V'$ and Thickening Lemmas (Lemmas 6, 7, and 8)

This module formalizes the Lorentzian signature geometry of the orthogonal complement
$V' = (\mathrm{span}(e, f))^\perp$ and proves Lemmas 6, 7, and 8 (`\label{lem:L2}`, and
`\label{lem:L3}`) from Michael Kapovich and Bernhard Leeb,
*Domains of discontinuity of Lorentzian affine group actions* (`arXiv:2301.03707v1`, L507–544).

## Main declarations

* `Papers.arxiv_2301_03707.OppositeFrame.timelikeVec`: a unit timelike vector $o \in V'$ with
  $q(o) = -1$.
* `Papers.arxiv_2301_03707.OppositeFrame.quadForm_pos_of_ortho_timelikeVec`: positive-definiteness
  of $q|_{V'}$ on the orthogonal complement $o^\perp \subset V'$.
* `Papers.arxiv_2301_03707.lem_L2_exists_opposite_ellipsoid_subset`: Lemma 6 (`\label{lem:L2}`,
  L507–513), showing that every neighborhood $N$ of $L$ in $Q_L$ contains an ellipsoid
  $E_{L, \hat{L}}$ for some $\hat{L} \in L^{\mathrm{opp}}$.
* `Papers.arxiv_2301_03707.isClosed_thickening_of_isCompact`: compactness and closedness of the
  fat thickening $\mathrm{Th}(C)$ for compact $C \subset \mathrm{F}_1$.
* `Papers.arxiv_2301_03707.lem_L1_thickening_inter_opp_ssubset`: Lemma 7 (`\label{lem:L1}`,
  L525–534), showing that for opposite lines $L, \hat{L}$ and compact
  $C \subset Q_{\hat{L}} \cap L^{\mathrm{opp}}$, $\mathrm{Th}(C) \cap L^{\mathrm{opp}}$ is a proper
  subset of $L^{\mathrm{opp}}$.
* `Papers.arxiv_2301_03707.lem_L3_thickening_ssubset_univ`: Lemma 8 (`\label{lem:L3}`,
  L537–543), showing that for compact $C \subset Q_L \setminus \{L\}$, $\mathrm{Th}(C)$ is a proper
  subset of $\mathrm{F}_1$.
-/

public section

namespace Papers.arxiv_2301_03707

open Set Topology Filter
open scoped LinearAlgebra.Projectivization

/-! ### 1. Lorentzian Signature Geometry of $V' = (\mathrm{span}(e, f))^\perp$ -/

private noncomputable def stdTimelike1 (n : ℕ) : AmbientSpace n :=
  EuclideanSpace.single (idxX1 n) 1 - EuclideanSpace.single (idxY1 n) 1

private noncomputable def stdTimelike2 (n : ℕ) : AmbientSpace n :=
  EuclideanSpace.single (idxX2 n) 1 - EuclideanSpace.single (idxY2 n) 1

private noncomputable def stdSpacelike1 (n : ℕ) : AmbientSpace n :=
  EuclideanSpace.single (idxX1 n) 1 + EuclideanSpace.single (idxY1 n) 1

private noncomputable def stdSpacelike2 (n : ℕ) : AmbientSpace n :=
  EuclideanSpace.single (idxX2 n) 1 + EuclideanSpace.single (idxY2 n) 1

private theorem bilinForm_stdTimelike1 (n : ℕ) (v : AmbientSpace n) :
    bilinForm n (stdTimelike1 n) v = (1 / 2 : ℝ) * (v (idxY1 n) - v (idxX1 n)) := by
  rw [bilinForm_apply, stdTimelike1]
  simp
  ring

private theorem bilinForm_stdTimelike2 (n : ℕ) (v : AmbientSpace n) :
    bilinForm n (stdTimelike2 n) v = (1 / 2 : ℝ) * (v (idxY2 n) - v (idxX2 n)) := by
  rw [bilinForm_apply, stdTimelike2]
  simp
  ring

private theorem quadForm_stdTimelike1 (n : ℕ) : quadForm n (stdTimelike1 n) = -1 := by
  rw [quadForm_apply_eq_bilinForm_self, bilinForm_stdTimelike1, stdTimelike1]
  simp
  ring

private theorem quadForm_stdTimelike2 (n : ℕ) : quadForm n (stdTimelike2 n) = -1 := by
  rw [quadForm_apply_eq_bilinForm_self, bilinForm_stdTimelike2, stdTimelike2]
  simp
  ring

private theorem bilinForm_stdTimelike1_stdTimelike2 (n : ℕ) :
    bilinForm n (stdTimelike1 n) (stdTimelike2 n) = 0 := by
  rw [bilinForm_stdTimelike1, stdTimelike2]
  simp

private theorem quadForm_stdSpacelike1 (n : ℕ) : quadForm n (stdSpacelike1 n) = 1 := by
  rw [quadForm_apply, stdSpacelike1]
  simp

private theorem quadForm_stdSpacelike2 (n : ℕ) : quadForm n (stdSpacelike2 n) = 1 := by
  rw [quadForm_apply, stdSpacelike2]
  simp

private theorem bilinForm_stdSpacelike1_stdSpacelike2 (n : ℕ) :
    bilinForm n (stdSpacelike1 n) (stdSpacelike2 n) = 0 := by
  rw [bilinForm_apply, stdSpacelike1, stdSpacelike2]
  simp

private theorem quadForm_add_two_sq_stdTimelike (n : ℕ) (v : AmbientSpace n) :
    quadForm n v + 2 * (bilinForm n (stdTimelike1 n) v) ^ 2 +
      2 * (bilinForm n (stdTimelike2 n) v) ^ 2 =
      (1 / 2 : ℝ) * (v (idxX1 n) ^ 2 + v (idxY1 n) ^ 2 + v (idxX2 n) ^ 2 + v (idxY2 n) ^ 2) +
      ∑ i : Fin n, v (idxZ n i) ^ 2 := by
  rw [quadForm_apply, bilinForm_stdTimelike1, bilinForm_stdTimelike2]
  ring

private theorem quadForm_add_two_sq_stdTimelike_nonneg (n : ℕ) (v : AmbientSpace n) :
    0 ≤ quadForm n v + 2 * (bilinForm n (stdTimelike1 n) v) ^ 2 +
      2 * (bilinForm n (stdTimelike2 n) v) ^ 2 := by
  rw [quadForm_add_two_sq_stdTimelike]
  have hsum : 0 ≤ ∑ i : Fin n, v (idxZ n i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg (v (idxZ n i))
  positivity

private theorem eq_zero_of_quadForm_add_two_sq_stdTimelike_nonpos {n : ℕ} {v : AmbientSpace n}
    (h : quadForm n v + 2 * (bilinForm n (stdTimelike1 n) v) ^ 2 +
      2 * (bilinForm n (stdTimelike2 n) v) ^ 2 ≤ 0) :
    v = 0 := by
  rw [quadForm_add_two_sq_stdTimelike] at h
  have hsum_nn : 0 ≤ ∑ i : Fin n, v (idxZ n i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg (v (idxZ n i))
  have hx1 : v (idxX1 n) = 0 := by
    nlinarith [sq_nonneg (v (idxX1 n)), sq_nonneg (v (idxY1 n)),
      sq_nonneg (v (idxX2 n)), sq_nonneg (v (idxY2 n))]
  have hy1 : v (idxY1 n) = 0 := by
    nlinarith [sq_nonneg (v (idxX1 n)), sq_nonneg (v (idxY1 n)),
      sq_nonneg (v (idxX2 n)), sq_nonneg (v (idxY2 n))]
  have hx2 : v (idxX2 n) = 0 := by
    nlinarith [sq_nonneg (v (idxX1 n)), sq_nonneg (v (idxY1 n)),
      sq_nonneg (v (idxX2 n)), sq_nonneg (v (idxY2 n))]
  have hy2 : v (idxY2 n) = 0 := by
    nlinarith [sq_nonneg (v (idxX1 n)), sq_nonneg (v (idxY1 n)),
      sq_nonneg (v (idxX2 n)), sq_nonneg (v (idxY2 n))]
  have hsum : ∑ i : Fin n, v (idxZ n i) ^ 2 = 0 := by
    nlinarith [sq_nonneg (v (idxX1 n)), sq_nonneg (v (idxY1 n)),
      sq_nonneg (v (idxX2 n)), sq_nonneg (v (idxY2 n))]
  have hz : ∀ i : Fin n, v (idxZ n i) = 0 := by
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      fun j _ ↦ sq_nonneg (v (idxZ n j))).mp hsum i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  ext k
  rcases k with (i | (i | i))
  · fin_cases i
    · exact hx1
    · exact hy1
  · fin_cases i
    · exact hx2
    · exact hy2
  · exact hz i

namespace OppositeFrame

variable {n : ℕ} (F : OppositeFrame n)

private noncomputable def rawTimelikeAmbient : AmbientSpace n :=
  let a₁ := bilinForm n (F.e - F.f) (stdTimelike1 n)
  let a₂ := bilinForm n (F.e - F.f) (stdTimelike2 n)
  if a₁ = 0 ∧ a₂ = 0 then stdTimelike1 n else a₂ • stdTimelike1 n - a₁ • stdTimelike2 n

private theorem bilinForm_sub_rawTimelikeAmbient :
    bilinForm n (F.e - F.f) F.rawTimelikeAmbient = 0 := by
  dsimp only [rawTimelikeAmbient]
  split_ifs with h
  · exact h.1
  · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring

private theorem quadForm_rawTimelikeAmbient_neg :
    quadForm n F.rawTimelikeAmbient < 0 := by
  dsimp only [rawTimelikeAmbient]
  split_ifs with h
  · rw [quadForm_stdTimelike1]
    norm_num
  · rw [quadForm_sub, quadForm_smul, quadForm_smul, quadForm_stdTimelike1, quadForm_stdTimelike2,
      LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul,
      bilinForm_stdTimelike1_stdTimelike2]
    have hne : bilinForm n (F.e - F.f) (stdTimelike1 n) ≠ 0 ∨
        bilinForm n (F.e - F.f) (stdTimelike2 n) ≠ 0 := by
      tauto
    rcases hne with h1 | h2
    · have : 0 < (bilinForm n (F.e - F.f) (stdTimelike1 n)) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (bilinForm n (F.e - F.f) (stdTimelike2 n))]
    · have : 0 < (bilinForm n (F.e - F.f) (stdTimelike2 n)) ^ 2 := sq_pos_of_ne_zero h2
      nlinarith [sq_nonneg (bilinForm n (F.e - F.f) (stdTimelike1 n))]

private noncomputable def rawTimelikeLorentz : F.lorentzSubspace :=
  F.projLorentz F.rawTimelikeAmbient

private theorem quadForm_rawTimelikeLorentz_neg :
    quadForm n F.rawTimelikeLorentz.1 < 0 := by
  have hsub := F.bilinForm_sub_rawTimelikeAmbient
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at hsub
  have hdecomp := F.decomp_eq F.rawTimelikeAmbient
  have hq := F.quadForm_decomp (bilinForm n F.f F.rawTimelikeAmbient)
    (bilinForm n F.e F.rawTimelikeAmbient) F.rawTimelikeLorentz
  rw [← rawTimelikeLorentz] at hdecomp
  rw [← hdecomp, hsub] at hq
  have hneg := F.quadForm_rawTimelikeAmbient_neg
  nlinarith [sq_nonneg (bilinForm n F.f F.rawTimelikeAmbient)]

/-- A unit timelike vector $o \in V'$ with $q(o) = -1$ (`main.tex`, L354, L511). -/
noncomputable def timelikeVec : F.lorentzSubspace :=
  (Real.sqrt (-quadForm n F.rawTimelikeLorentz.1))⁻¹ • F.rawTimelikeLorentz

@[simp]
theorem quadForm_timelikeVec : quadForm n F.timelikeVec.1 = -1 := by
  rw [timelikeVec, Submodule.coe_smul, quadForm_smul]
  have hneg := F.quadForm_rawTimelikeLorentz_neg
  have hpos : 0 < -quadForm n F.rawTimelikeLorentz.1 := neg_pos.mpr hneg
  have hne : quadForm n F.rawTimelikeLorentz.1 ≠ 0 := ne_of_lt hneg
  rw [inv_pow, Real.sq_sqrt (le_of_lt hpos)]
  field_simp

theorem lorentzQuadForm_timelikeVec : F.lorentzQuadForm F.timelikeVec = -1 := by
  rw [lorentzQuadForm_apply, F.quadForm_timelikeVec]

@[simp]
theorem bilinForm_timelikeVec_self :
    bilinForm n F.timelikeVec.1 F.timelikeVec.1 = -1 := by
  rw [← quadForm_apply_eq_bilinForm_self, F.quadForm_timelikeVec]

theorem timelikeVec_ne_zero : F.timelikeVec ≠ 0 := by
  intro h
  have hq := F.quadForm_timelikeVec
  rw [h, Submodule.coe_zero, map_zero] at hq
  norm_num at hq

theorem coe_timelikeVec_ne_zero : (F.timelikeVec : AmbientSpace n) ≠ 0 := by
  intro h
  exact F.timelikeVec_ne_zero (Subtype.ext h)

private theorem quadForm_sub_ef : quadForm n (F.e - F.f) = -2 := by
  rw [quadForm_sub, F.quadForm_e, F.quadForm_f, F.bilinForm_e_f]
  ring

private theorem bilinForm_sub_ef_of_mem {w : AmbientSpace n} (hw : w ∈ F.lorentzSubspace) :
    bilinForm n (F.e - F.f) w = 0 := by
  rw [map_sub, LinearMap.sub_apply, F.bilinForm_e_of_mem hw, F.bilinForm_f_of_mem hw, sub_zero]

private theorem det_stdTimelike_sub_timelikeVec_ne_zero :
    bilinForm n (stdTimelike1 n) (F.e - F.f) * bilinForm n (stdTimelike2 n) F.timelikeVec.1 -
      bilinForm n (stdTimelike2 n) (F.e - F.f) * bilinForm n (stdTimelike1 n) F.timelikeVec.1 ≠
      0 := by
  intro hdet
  let o₀ : AmbientSpace n := F.e - F.f
  let o : AmbientSpace n := F.timelikeVec.1
  let a₁ := bilinForm n (stdTimelike1 n) o₀
  let a₂ := bilinForm n (stdTimelike2 n) o₀
  let b₁ := bilinForm n (stdTimelike1 n) o
  let b₂ := bilinForm n (stdTimelike2 n) o
  have hq_comb : ∀ c₀ c₁ : ℝ, quadForm n (c₀ • o₀ + c₁ • o) = -2 * c₀ ^ 2 - c₁ ^ 2 := by
    intro c₀ c₁
    rw [quadForm_add, quadForm_smul, quadForm_smul, F.quadForm_sub_ef, F.quadForm_timelikeVec,
      LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul,
      F.bilinForm_sub_ef_of_mem F.timelikeVec.2]
    ring
  have hu₁ : b₂ = 0 := by
    have h1 : bilinForm n (stdTimelike1 n) (b₂ • o₀ - a₂ • o) = 0 := by
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [a₁, a₂, b₁, b₂, o₀, o] at hdet ⊢
      linarith
    have h2 : bilinForm n (stdTimelike2 n) (b₂ • o₀ - a₂ • o) = 0 := by
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [a₂, b₂]
      ring
    have h3 := quadForm_add_two_sq_stdTimelike_nonneg n (b₂ • o₀ - a₂ • o)
    have h4 : b₂ • o₀ - a₂ • o = b₂ • o₀ + (-a₂) • o := by rw [neg_smul, sub_eq_add_neg]
    rw [h1, h2, h4, hq_comb] at h3
    nlinarith [sq_nonneg b₂, sq_nonneg a₂]
  have hu₂ : b₁ = 0 := by
    have h1 : bilinForm n (stdTimelike1 n) (b₁ • o₀ - a₁ • o) = 0 := by
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [a₁, b₁]
      ring
    have h2 : bilinForm n (stdTimelike2 n) (b₁ • o₀ - a₁ • o) = 0 := by
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [a₁, a₂, b₁, b₂, o₀, o] at hdet ⊢
      linarith
    have h3 := quadForm_add_two_sq_stdTimelike_nonneg n (b₁ • o₀ - a₁ • o)
    have h4 : b₁ • o₀ - a₁ • o = b₁ • o₀ + (-a₁) • o := by rw [neg_smul, sub_eq_add_neg]
    rw [h1, h2, h4, hq_comb] at h3
    nlinarith [sq_nonneg b₁, sq_nonneg a₁]
  have ho := quadForm_add_two_sq_stdTimelike_nonneg n o
  change 0 ≤ quadForm n o + 2 * b₁ ^ 2 + 2 * b₂ ^ 2 at ho
  rw [F.quadForm_timelikeVec, hu₁, hu₂] at ho
  norm_num at ho

private theorem quadForm_timelike_comb_of_ortho {z : F.lorentzSubspace}
    (hz : bilinForm n F.timelikeVec.1 z.1 = 0) :
    ∃ c₀ c₁ c₂ : ℝ,
      c₂ ≠ 0 ∧
      bilinForm n (stdTimelike1 n) (c₀ • (F.e - F.f) + c₁ • F.timelikeVec.1 + c₂ • z.1) = 0 ∧
      bilinForm n (stdTimelike2 n) (c₀ • (F.e - F.f) + c₁ • F.timelikeVec.1 + c₂ • z.1) = 0 ∧
      quadForm n (c₀ • (F.e - F.f) + c₁ • F.timelikeVec.1 + c₂ • z.1) =
        -2 * c₀ ^ 2 - c₁ ^ 2 + c₂ ^ 2 * quadForm n z.1 := by
  let a₁ := bilinForm n (stdTimelike1 n) (F.e - F.f)
  let a₂ := bilinForm n (stdTimelike2 n) (F.e - F.f)
  let b₁ := bilinForm n (stdTimelike1 n) F.timelikeVec.1
  let b₂ := bilinForm n (stdTimelike2 n) F.timelikeVec.1
  let d₁ := bilinForm n (stdTimelike1 n) z.1
  let d₂ := bilinForm n (stdTimelike2 n) z.1
  refine ⟨b₁ * d₂ - b₂ * d₁, a₂ * d₁ - a₁ * d₂, a₁ * b₂ - a₂ * b₁,
    F.det_stdTimelike_sub_timelikeVec_ne_zero, ?_, ?_, ?_⟩
  · simp only [map_add, map_smul, smul_eq_mul, a₁, a₂, b₁, b₂, d₁, d₂]
    ring
  · simp only [map_add, map_smul, smul_eq_mul, a₁, a₂, b₁, b₂, d₁, d₂]
    ring
  · rw [quadForm_add, quadForm_add, quadForm_smul, quadForm_smul, quadForm_smul,
      F.quadForm_sub_ef, F.quadForm_timelikeVec]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      F.bilinForm_sub_ef_of_mem F.timelikeVec.2, F.bilinForm_sub_ef_of_mem z.2, hz]
    ring

/-- On the orthogonal complement $o^\perp \subset V'$ of $o = F.\mathrm{timelikeVec}$, the
quadratic form $q$ is non-negative (`main.tex`, L354). -/
theorem quadForm_nonneg_of_ortho_timelikeVec {z : F.lorentzSubspace}
    (hz : bilinForm n F.timelikeVec.1 z.1 = 0) :
    0 ≤ quadForm n z.1 := by
  obtain ⟨c₀, c₁, c₂, hc₂, hv1, hv2, hqv⟩ := F.quadForm_timelike_comb_of_ortho hz
  have hnn := quadForm_add_two_sq_stdTimelike_nonneg n
    (c₀ • (F.e - F.f) + c₁ • F.timelikeVec.1 + c₂ • z.1)
  rw [hv1, hv2, hqv] at hnn
  have hc₂_sq : 0 < c₂ ^ 2 := sq_pos_of_ne_zero hc₂
  nlinarith [sq_nonneg c₀, sq_nonneg c₁]

/-- On the orthogonal complement $o^\perp \subset V'$ of $o = F.\mathrm{timelikeVec}$, the
quadratic form $q$ is strictly positive-definite (`main.tex`, L354). -/
theorem quadForm_pos_of_ortho_timelikeVec {z : F.lorentzSubspace}
    (hz : bilinForm n F.timelikeVec.1 z.1 = 0) (hne : z ≠ 0) :
    0 < quadForm n z.1 := by
  rcases lt_or_eq_of_le (F.quadForm_nonneg_of_ortho_timelikeVec hz) with hlt | heq
  · exact hlt
  · exfalso
    obtain ⟨c₀, c₁, c₂, hc₂, hv1, hv2, hqv⟩ := F.quadForm_timelike_comb_of_ortho hz
    rw [← heq, mul_zero, add_zero] at hqv
    have hnn := quadForm_add_two_sq_stdTimelike_nonneg n
      (c₀ • (F.e - F.f) + c₁ • F.timelikeVec.1 + c₂ • z.1)
    rw [hv1, hv2, hqv] at hnn
    have hc₀ : c₀ = 0 := by nlinarith [sq_nonneg c₀, sq_nonneg c₁]
    have hc₁ : c₁ = 0 := by nlinarith [sq_nonneg c₀, sq_nonneg c₁]
    have hv0 : c₀ • (F.e - F.f) + c₁ • F.timelikeVec.1 + c₂ • z.1 = 0 := by
      apply eq_zero_of_quadForm_add_two_sq_stdTimelike_nonpos
      rw [hv1, hv2, hqv, hc₀, hc₁]
      norm_num
    rw [hc₀, hc₁, zero_smul, zero_smul, add_zero, zero_add] at hv0
    have hz0 : z.1 = 0 := (smul_eq_zero.mp hv0).resolve_left hc₂
    exact hne (Subtype.ext hz0)

/-- Any null vector $w \in V'$ that is orthogonal to $o = F.\mathrm{timelikeVec}$ must be zero. -/
theorem eq_zero_of_quadForm_eq_zero_of_ortho_timelikeVec {w : F.lorentzSubspace}
    (hq : quadForm n w.1 = 0) (ho : bilinForm n F.timelikeVec.1 w.1 = 0) :
    w = 0 := by
  by_contra hne
  exact ne_of_gt (F.quadForm_pos_of_ortho_timelikeVec ho hne) hq

/-- Every nonzero null vector $w \in V'$ pairs non-trivially with the timelike vector
$o = F.\mathrm{timelikeVec}$: $\langle o, w \rangle \ne 0$. -/
theorem bilinForm_timelikeVec_ne_zero_of_quadForm_eq_zero {w : F.lorentzSubspace}
    (hq : quadForm n w.1 = 0) (hne : w ≠ 0) :
    bilinForm n F.timelikeVec.1 w.1 ≠ 0 :=
  fun ho ↦ hne (F.eq_zero_of_quadForm_eq_zero_of_ortho_timelikeVec hq ho)

private noncomputable def rawSpacelikeAmbient : AmbientSpace n :=
  let a₁ := bilinForm n (F.e + F.f) (stdSpacelike1 n)
  let a₂ := bilinForm n (F.e + F.f) (stdSpacelike2 n)
  if a₁ = 0 ∧ a₂ = 0 then stdSpacelike1 n else a₂ • stdSpacelike1 n - a₁ • stdSpacelike2 n

private theorem bilinForm_add_rawSpacelikeAmbient :
    bilinForm n (F.e + F.f) F.rawSpacelikeAmbient = 0 := by
  dsimp only [rawSpacelikeAmbient]
  split_ifs with h
  · exact h.1
  · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring

private theorem quadForm_rawSpacelikeAmbient_pos :
    0 < quadForm n F.rawSpacelikeAmbient := by
  dsimp only [rawSpacelikeAmbient]
  split_ifs with h
  · rw [quadForm_stdSpacelike1]
    norm_num
  · rw [quadForm_sub, quadForm_smul, quadForm_smul, quadForm_stdSpacelike1, quadForm_stdSpacelike2,
      LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul,
      bilinForm_stdSpacelike1_stdSpacelike2]
    have hne : bilinForm n (F.e + F.f) (stdSpacelike1 n) ≠ 0 ∨
        bilinForm n (F.e + F.f) (stdSpacelike2 n) ≠ 0 := by
      tauto
    rcases hne with h1 | h2
    · have : 0 < (bilinForm n (F.e + F.f) (stdSpacelike1 n)) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (bilinForm n (F.e + F.f) (stdSpacelike2 n))]
    · have : 0 < (bilinForm n (F.e + F.f) (stdSpacelike2 n)) ^ 2 := sq_pos_of_ne_zero h2
      nlinarith [sq_nonneg (bilinForm n (F.e + F.f) (stdSpacelike1 n))]

private noncomputable def rawSpacelikeOrtho : F.lorentzSubspace :=
  let w := F.projLorentz F.rawSpacelikeAmbient
  w + bilinForm n F.timelikeVec.1 w.1 • F.timelikeVec

private theorem bilinForm_timelikeVec_rawSpacelikeOrtho :
    bilinForm n F.timelikeVec.1 F.rawSpacelikeOrtho.1 = 0 := by
  dsimp only [rawSpacelikeOrtho]
  simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, smul_eq_mul,
    F.bilinForm_timelikeVec_self]
  ring

private theorem quadForm_rawSpacelikeOrtho_pos :
    0 < quadForm n F.rawSpacelikeOrtho.1 := by
  let w := F.projLorentz F.rawSpacelikeAmbient
  have hadd := F.bilinForm_add_rawSpacelikeAmbient
  rw [map_add, LinearMap.add_apply, add_eq_zero_iff_eq_neg] at hadd
  have hdecomp := F.decomp_eq F.rawSpacelikeAmbient
  have hq := F.quadForm_decomp (bilinForm n F.f F.rawSpacelikeAmbient)
    (bilinForm n F.e F.rawSpacelikeAmbient) w
  rw [← hdecomp, hadd] at hq
  have hqw : 0 < quadForm n w.1 := by
    have hpos := F.quadForm_rawSpacelikeAmbient_pos
    nlinarith [sq_nonneg (bilinForm n F.f F.rawSpacelikeAmbient)]
  dsimp only [rawSpacelikeOrtho]
  rw [Submodule.coe_add, Submodule.coe_smul, quadForm_add, quadForm_smul,
    F.quadForm_timelikeVec, LinearMap.map_smul, smul_eq_mul,
    bilinForm_comm n w.1 F.timelikeVec.1]
  nlinarith [sq_nonneg (bilinForm n F.timelikeVec.1 w.1)]

/-- A unit spacelike vector $s \in V'$ orthogonal to $o = F.\mathrm{timelikeVec}$ with
$q(s) = 1$. -/
noncomputable def spacelikeVec : F.lorentzSubspace :=
  (Real.sqrt (quadForm n F.rawSpacelikeOrtho.1))⁻¹ • F.rawSpacelikeOrtho

@[simp]
theorem bilinForm_timelikeVec_spacelikeVec :
    bilinForm n F.timelikeVec.1 F.spacelikeVec.1 = 0 := by
  rw [spacelikeVec, Submodule.coe_smul, LinearMap.map_smul, smul_eq_mul,
    F.bilinForm_timelikeVec_rawSpacelikeOrtho, mul_zero]

@[simp]
theorem quadForm_spacelikeVec : quadForm n F.spacelikeVec.1 = 1 := by
  rw [spacelikeVec, Submodule.coe_smul, quadForm_smul]
  have hpos := F.quadForm_rawSpacelikeOrtho_pos
  rw [inv_pow, Real.sq_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]

@[simp]
theorem bilinForm_spacelikeVec_self :
    bilinForm n F.spacelikeVec.1 F.spacelikeVec.1 = 1 := by
  rw [← quadForm_apply_eq_bilinForm_self, F.quadForm_spacelikeVec]

/-- A nonzero null vector $o + s \in V'$ with $q(o + s) = 0$. -/
noncomputable def nullVec : F.lorentzSubspace :=
  F.timelikeVec + F.spacelikeVec

@[simp]
theorem quadForm_nullVec : quadForm n F.nullVec.1 = 0 := by
  rw [nullVec, Submodule.coe_add, quadForm_add, F.quadForm_timelikeVec, F.quadForm_spacelikeVec,
    F.bilinForm_timelikeVec_spacelikeVec]
  ring

theorem nullVec_ne_zero : F.nullVec ≠ 0 := by
  intro h
  have hb : bilinForm n F.timelikeVec.1 F.nullVec.1 = -1 := by
    rw [nullVec, Submodule.coe_add, map_add, F.bilinForm_timelikeVec_self,
      F.bilinForm_timelikeVec_spacelikeVec, add_zero]
  rw [h, Submodule.coe_zero, map_zero] at hb
  norm_num at hb

/-- The affine hyperplane $H = h(o^\perp) \subset L^{\mathrm{opp}}$ in the proof of Lemma 7
(`main.tex`, L529). -/
noncomputable def orthoHyperplane : Set (F1 n) :=
  F.schubertMap '' { v' : F.lorentzSubspace | bilinForm n F.timelikeVec.1 v'.1 = 0 }

theorem orthoHyperplane_subset_oppositeCell :
    F.orthoHyperplane ⊆ OppositeCell F.L := by
  rintro _ ⟨v', _, rfl⟩
  exact F.schubertMap_mem_oppositeCell v'

/-- The hyperplane $H = h(o^\perp) \subset L^{\mathrm{opp}}$ intersects $Q_{\hat{L}}$ only at
$\hat{L}$ (`main.tex`, L529). -/
theorem orthoHyperplane_inter_quadricAtInfinity_Lhat :
    F.orthoHyperplane ∩ QuadricAtInfinity F.Lhat = {F.Lhat} := by
  ext M
  simp only [orthoHyperplane, mem_inter_iff, mem_image, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨⟨v', hv', rfl⟩, hQ⟩
    rw [Lhat_def, schubertMap_eq_mk, mem_quadricAtInfinity_iff, spanIsotropic_mk_iff,
      schubertVec_def] at hQ
    simp only [map_add, map_smul, smul_eq_mul, F.bilinForm_f_e, F.bilinForm_f_f,
      F.bilinForm_f_of_mem v'.2, mul_one, add_zero] at hQ
    have hq : quadForm n v'.1 = 0 := by linarith
    have hv0 : v' = 0 := F.eq_zero_of_quadForm_eq_zero_of_ortho_timelikeVec hq hv'
    rw [hv0, F.schubertMap_zero]
  · rintro rfl
    refine ⟨⟨0, ?_, F.schubertMap_zero⟩, self_mem_quadricAtInfinity F.Lhat⟩
    rw [Submodule.coe_zero, map_zero]

end OppositeFrame

/-! ### 2. Unit Null Sphere Lifting to $\mathrm{F}_1$ -/

private theorem mem_oppositeCell_iff_not_mem_quadricAtInfinity {n : ℕ} (L L' : F1 n) :
    L' ∈ OppositeCell L ↔ L' ∉ QuadricAtInfinity L := by
  rw [mem_oppositeCell_iff, areOpposite_iff_not_spanIsotropic, mem_quadricAtInfinity_iff]

private noncomputable def UnitNullSphere (n : ℕ) : Set (AmbientSpace n) :=
  Metric.sphere (0 : AmbientSpace n) 1 ∩ { v | quadForm n v = 0 }

private theorem isCompact_unitNullSphere (n : ℕ) : IsCompact (UnitNullSphere n) :=
  (isCompact_sphere 0 1).inter_right (isClosed_eq (continuous_quadForm n) continuous_const)

private instance instCompactSpaceUnitNullSphere (n : ℕ) : CompactSpace (UnitNullSphere n) :=
  isCompact_iff_compactSpace.mp (isCompact_unitNullSphere n)

private theorem norm_eq_one_of_mem_unitNullSphere {n : ℕ} (v : UnitNullSphere n) :
    ‖(v : AmbientSpace n)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp v.2.1

private theorem coe_ne_zero_of_mem_unitNullSphere {n : ℕ} (v : UnitNullSphere n) :
    (v : AmbientSpace n) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_eq_one_of_mem_unitNullSphere v]; exact one_ne_zero)

private theorem quadForm_eq_zero_of_mem_unitNullSphere {n : ℕ} (v : UnitNullSphere n) :
    quadForm n (v : AmbientSpace n) = 0 :=
  v.2.2

private noncomputable def unitNullToF1 {n : ℕ} (v : UnitNullSphere n) : F1 n :=
  ⟨Projectivization.mk ℝ v.1 (coe_ne_zero_of_mem_unitNullSphere v),
    (mem_isotropicGrassmannianSet_iff _).mpr
      ((isIsotropicLine_mk_iff v.1 (coe_ne_zero_of_mem_unitNullSphere v)).mpr
        (quadForm_eq_zero_of_mem_unitNullSphere v))⟩

private theorem unitNullToF1_eq_mk {n : ℕ} (v : UnitNullSphere n) :
    unitNullToF1 v = F1.mk v.1 (coe_ne_zero_of_mem_unitNullSphere v)
      (quadForm_eq_zero_of_mem_unitNullSphere v) := by
  ext1
  rw [unitNullToF1, F1.coe_mk]

private theorem continuous_unitNullToF1 (n : ℕ) : Continuous (unitNullToF1 (n := n)) :=
  Continuous.subtype_mk (Projectivization.continuous_mk continuous_subtype_val _) _

private theorem surjective_unitNullToF1 (n : ℕ) :
    Function.Surjective (unitNullToF1 (n := n)) := by
  intro L
  have hrep : L.1.rep ≠ 0 := L.1.rep_ne_zero
  let u : AmbientSpace n := ‖L.1.rep‖⁻¹ • L.1.rep
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hrep
  have hu_quad : quadForm n u = 0 := by
    dsimp only [u]
    rw [quadForm_smul, L.quadForm_rep, mul_zero]
  refine ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu_norm, hu_quad⟩, ?_⟩
  ext1
  rw [unitNullToF1_eq_mk, F1.coe_mk]
  conv_rhs => rw [← L.1.mk_rep]
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨‖L.1.rep‖⁻¹, rfl⟩

private theorem unitNullToF1_mem_quadricAtInfinity_mk_iff {n : ℕ} (v : UnitNullSphere n)
    {w : AmbientSpace n} (hw : w ≠ 0) (hqw : quadForm n w = 0) :
    unitNullToF1 v ∈ QuadricAtInfinity (F1.mk w hw hqw) ↔ bilinForm n w v.1 = 0 := by
  rw [unitNullToF1_eq_mk, mem_quadricAtInfinity_iff, spanIsotropic_mk_iff]

private theorem unitNullToF1_mem_quadricAtInfinity_unitNullToF1_iff {n : ℕ}
    (u v : UnitNullSphere n) :
    unitNullToF1 v ∈ QuadricAtInfinity (unitNullToF1 u) ↔ bilinForm n u.1 v.1 = 0 := by
  rw [unitNullToF1_eq_mk, unitNullToF1_eq_mk, mem_quadricAtInfinity_iff, spanIsotropic_mk_iff]

/-! ### 3. Lemma 6: Neighborhoods of $L$ in $Q_L$ Contain Opposite Ellipsoids -/

/-- Open-neighborhood version of **Lemma 6** (`\label{lem:L2}`, `main.tex`, L507–513):
for every open neighborhood $U$ of $L$ in $\mathrm{F}_1$, there exists
$\hat{L} \in L^{\mathrm{opp}}$ such that $E_{L, \hat{L}} \subseteq U$. -/
theorem lem_L2_exists_opposite_ellipsoid_subset_of_isOpen {n : ℕ} (L : F1 n) {U : Set (F1 n)}
    (hU : IsOpen U) (hLU : L ∈ U) :
    ∃ Lhat ∈ OppositeCell L, ConicIntersection L Lhat ⊆ U := by
  obtain ⟨F, rfl⟩ := exists_oppositeFrame L
  let o := F.timelikeVec
  let K : Set (UnitNullSphere n) :=
    { v : UnitNullSphere n | bilinForm n F.e v.1 = 0 } ∩ (unitNullToF1 ⁻¹' U)ᶜ
  have hK_closed : IsClosed K := by
    refine IsClosed.inter ?_ (hU.preimage (continuous_unitNullToF1 n)).isClosed_compl
    exact isClosed_eq
      ((bilinForm n F.e).continuous_of_finiteDimensional.comp continuous_subtype_val)
      continuous_const
  have hK_compact : IsCompact K := hK_closed.isCompact
  have hK_ortho_ne : ∀ v ∈ K, bilinForm n o.1 (F.projLorentz v.1).1 ≠ 0 := by
    intro v hv hbo
    have hfe : bilinForm n F.e v.1 = 0 := hv.1
    have hvU : unitNullToF1 v ∉ U := hv.2
    let α := bilinForm n F.f v.1
    let w := F.projLorentz v.1
    have hdecomp := F.decomp_eq v.1
    have hq := F.quadForm_decomp α (bilinForm n F.e v.1) w
    rw [← hdecomp, quadForm_eq_zero_of_mem_unitNullSphere v, hfe, mul_zero, zero_add] at hq
    have hw0 : F.projLorentz v.1 = 0 :=
      F.eq_zero_of_quadForm_eq_zero_of_ortho_timelikeVec hq.symm hbo
    have hv_eq : v.1 = α • F.e := by
      rw [hdecomp, hfe, zero_smul, add_zero, hw0, Submodule.coe_zero, add_zero]
    have hα : α ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hv_eq
      exact coe_ne_zero_of_mem_unitNullSphere v hv_eq
    have hmk : unitNullToF1 v = F.L := by
      ext1
      rw [unitNullToF1_eq_mk, OppositeFrame.L_def, F1.coe_mk, F1.coe_mk,
        Projectivization.mk_eq_mk_iff']
      exact ⟨α, hv_eq.symm⟩
    exact hvU (hmk ▸ hLU)
  let φ : UnitNullSphere n → ℝ := fun v ↦
    |bilinForm n F.f v.1| / |bilinForm n o.1 (F.projLorentz v.1).1|
  have hφ_cont : ContinuousOn φ K := by
    refine ContinuousOn.div ?_ ?_ fun v hv ↦ abs_ne_zero.mpr (hK_ortho_ne v hv)
    · exact (continuous_abs.comp
        ((bilinForm n F.f).continuous_of_finiteDimensional.comp
          continuous_subtype_val)).continuousOn
    · exact (continuous_abs.comp
        ((bilinForm n o.1).continuous_of_finiteDimensional.comp
          (continuous_subtype_val.comp
            (F.projLorentz.continuous_of_finiteDimensional.comp
              continuous_subtype_val)))).continuousOn
  obtain ⟨R, hR⟩ := bddAbove_def.mp (hK_compact.image_of_continuousOn hφ_cont).bddAbove
  let t : ℝ := max R 0 + 1
  have ht_pos : 0 < t := by
    dsimp only [t]
    linarith [le_max_right R 0]
  refine ⟨F.schubertMap (t • o), F.schubertMap_mem_oppositeCell (t • o), ?_⟩
  intro L' hL'
  obtain ⟨v, rfl⟩ := surjective_unitNullToF1 n L'
  rw [mem_conicIntersection_iff] at hL'
  rcases hL' with ⟨hQL, hQLhat⟩
  rw [OppositeFrame.L_def, unitNullToF1_mem_quadricAtInfinity_mk_iff] at hQL
  rw [F.schubertMap_eq_mk, unitNullToF1_mem_quadricAtInfinity_mk_iff,
    F.schubertVec_def] at hQLhat
  have hdecomp := F.decomp_eq v.1
  rw [hQL, zero_smul, add_zero] at hdecomp
  have hrel : bilinForm n F.f v.1 + t * bilinForm n o.1 (F.projLorentz v.1).1 = 0 := by
    have h1 := hQLhat
    conv_lhs at h1 => rw [hdecomp]
    simp only [Submodule.coe_smul, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, F.bilinForm_e_e, F.bilinForm_f_e, F.bilinForm_of_mem_e o.2,
      F.bilinForm_e_of_mem (F.projLorentz v.1).2, F.bilinForm_f_of_mem (F.projLorentz v.1).2] at h1
    linarith
  by_contra hvU
  have hvK : v ∈ K := ⟨hQL, hvU⟩
  have hbo_ne : |bilinForm n o.1 (F.projLorentz v.1).1| ≠ 0 :=
    abs_ne_zero.mpr (hK_ortho_ne v hvK)
  have habs : |bilinForm n F.f v.1| = t * |bilinForm n o.1 (F.projLorentz v.1).1| := by
    have h2 : bilinForm n F.f v.1 = -(t * bilinForm n o.1 (F.projLorentz v.1).1) := by
      linarith
    rw [h2, abs_neg, abs_mul, abs_of_pos ht_pos]
  have hφv : φ v = t := by
    dsimp only [φ]
    rw [habs, mul_div_cancel_right₀ t hbo_ne]
  have hle : t ≤ R := hφv ▸ hR (φ v) ⟨v, hvK, rfl⟩
  dsimp only [t] at hle
  linarith [le_max_left R 0]

/-- **Lemma 6** (`\label{lem:L2}`, `main.tex`, L507–513): For each neighborhood $N$ of $L$ in
$Q_L$, there exists $\hat{L} \in L^{\mathrm{opp}}$ such that $E_{L, \hat{L}} \subseteq N$. -/
theorem lem_L2_exists_opposite_ellipsoid_subset {n : ℕ} (L : F1 n) {N : Set (F1 n)}
    (hN : N ∈ 𝓝[QuadricAtInfinity L] L) :
    ∃ Lhat ∈ OppositeCell L, ConicIntersection L Lhat ⊆ N := by
  rw [mem_nhdsWithin] at hN
  rcases hN with ⟨U, hU_open, hLU, hUN⟩
  obtain ⟨Lhat, hLhat, hsub⟩ := lem_L2_exists_opposite_ellipsoid_subset_of_isOpen L hU_open hLU
  exact ⟨Lhat, hLhat, fun L' hL' ↦
    hUN ⟨hsub hL', ((mem_conicIntersection_iff L Lhat L').mp hL').1⟩⟩

/-! ### 4. Compactness and Closedness of the Thickening $\mathrm{Th}(C)$ -/

/-- For any compact subset $C \subset \mathrm{F}_1$, its thickening
$\mathrm{Th}(C) = \bigcup_{L' \in C} Q_{L'}$ is compact. -/
theorem isCompact_thickening_of_isCompact {n : ℕ} {C : Set (F1 n)} (hC : IsCompact C) :
    IsCompact (thickening C) := by
  let W : Set (UnitNullSphere n × UnitNullSphere n) :=
    ((unitNullToF1 ⁻¹' C) ×ˢ Set.univ) ∩
      { p : UnitNullSphere n × UnitNullSphere n | bilinForm n p.1.1 p.2.1 = 0 }
  have hW_closed : IsClosed W := by
    refine IsClosed.inter ((hC.isClosed.preimage (continuous_unitNullToF1 n)).prod isClosed_univ) ?_
    exact isClosed_eq
      ((continuous_bilinForm n).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)))
      continuous_const
  have himg : (fun p : UnitNullSphere n × UnitNullSphere n ↦ unitNullToF1 p.2) '' W =
      thickening C := by
    ext M
    simp only [W, mem_image, mem_inter_iff, mem_prod, mem_preimage, mem_univ, and_true,
      mem_ofPred_eq, mem_thickening_iff]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨huC, huv⟩, rfl⟩
      exact ⟨unitNullToF1 u, huC,
        (unitNullToF1_mem_quadricAtInfinity_unitNullToF1_iff u v).mpr huv⟩
    · rintro ⟨L', hL'C, hML'⟩
      obtain ⟨u, rfl⟩ := surjective_unitNullToF1 n L'
      obtain ⟨v, rfl⟩ := surjective_unitNullToF1 n M
      exact ⟨(u, v),
        ⟨hL'C, (unitNullToF1_mem_quadricAtInfinity_unitNullToF1_iff u v).mp hML'⟩, rfl⟩
  rw [← himg]
  exact hW_closed.isCompact.image ((continuous_unitNullToF1 n).comp continuous_snd)

/-- For any compact subset $C \subset \mathrm{F}_1$, its thickening
$\mathrm{Th}(C) = \bigcup_{L' \in C} Q_{L'}$ is closed in $\mathrm{F}_1$. -/
theorem isClosed_thickening_of_isCompact {n : ℕ} {C : Set (F1 n)} (hC : IsCompact C) :
    IsClosed (thickening C) :=
  (isCompact_thickening_of_isCompact hC).isClosed

/-! ### 5. Lemma 7 and Lemma 8: Properness of Thickenings -/

/-- Quantitative form of **Lemma 7** (`\label{lem:L1}`, `main.tex`, L525–534):
for any opposite frame $F$ and any compact subset $C \subseteq Q_{\hat{L}} \cap L^{\mathrm{opp}}$,
there exists a point $M \in H = F.\mathrm{orthoHyperplane} \subseteq L^{\mathrm{opp}}$ such that
$M \in \hat{L}^{\mathrm{opp}}$ and $M \notin \mathrm{Th}(C)$. -/
theorem OppositeFrame.exists_mem_orthoHyperplane_not_mem_thickening {n : ℕ}
    (F : OppositeFrame n) {C : Set (F1 n)}
    (hC_sub : C ⊆ QuadricAtInfinity F.Lhat ∩ OppositeCell F.L) (hC : IsCompact C) :
    ∃ M ∈ F.orthoHyperplane, M ∈ OppositeCell F.Lhat ∧ M ∉ thickening C := by
  let s := F.spacelikeVec
  have hqs : quadForm n s.1 = 1 := F.quadForm_spacelikeVec
  let K : Set (UnitNullSphere n) := unitNullToF1 ⁻¹' C
  have hK_compact : IsCompact K :=
    (hC.isClosed.preimage (continuous_unitNullToF1 n)).isCompact
  have hK_e_ne : ∀ v ∈ K, bilinForm n F.e v.1 ≠ 0 := by
    intro v hv hfe
    have hvC : unitNullToF1 v ∈ OppositeCell F.L := (hC_sub hv).2
    rw [mem_oppositeCell_iff_not_mem_quadricAtInfinity,
      OppositeFrame.L_def, unitNullToF1_mem_quadricAtInfinity_mk_iff] at hvC
    exact hvC hfe
  have hK_f_eq : ∀ v ∈ K, bilinForm n F.f v.1 = 0 := by
    intro v hv
    have hvC : unitNullToF1 v ∈ QuadricAtInfinity F.Lhat := (hC_sub hv).1
    rw [OppositeFrame.Lhat_def, unitNullToF1_mem_quadricAtInfinity_mk_iff] at hvC
    exact hvC
  let ψ : UnitNullSphere n → ℝ := fun v ↦
    2 * (bilinForm n s.1 (F.projLorentz v.1).1 / bilinForm n F.e v.1)
  have hψ_cont : ContinuousOn ψ K := by
    refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ hK_e_ne)
    · exact ((bilinForm n s.1).continuous_of_finiteDimensional.comp
        (continuous_subtype_val.comp
          (F.projLorentz.continuous_of_finiteDimensional.comp
            continuous_subtype_val))).continuousOn
    · exact ((bilinForm n F.e).continuous_of_finiteDimensional.comp
        continuous_subtype_val).continuousOn
  obtain ⟨R, hR⟩ := bddAbove_def.mp (hK_compact.image_of_continuousOn hψ_cont).bddAbove
  let t : ℝ := max R 0 + 1
  have ht_pos : 0 < t := by
    dsimp only [t]
    linarith [le_max_right R 0]
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  let M : F1 n := F.schubertMap (t • s)
  have hM_hyp : M ∈ F.orthoHyperplane := by
    refine ⟨t • s, ?_, rfl⟩
    rw [mem_ofPred_eq, Submodule.coe_smul, LinearMap.map_smul, smul_eq_mul,
      F.bilinForm_timelikeVec_spacelikeVec, mul_zero]
  have hM_opp_Lhat : M ∈ OppositeCell F.Lhat := by
    dsimp only [M]
    rw [F.schubertMap_eq_mk, OppositeFrame.Lhat_def, mem_oppositeCell_iff, areOpposite_mk_iff,
      F.schubertVec_def]
    simp only [Submodule.coe_smul, quadForm_smul, hqs, mul_one,
      map_add, map_smul, smul_eq_mul, F.bilinForm_f_e, F.bilinForm_f_f,
      F.bilinForm_f_of_mem s.2, add_zero]
    have ht_sq : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    linarith
  refine ⟨M, hM_hyp, hM_opp_Lhat, ?_⟩
  rw [mem_thickening_iff]
  rintro ⟨L', hL'C, hML'⟩
  obtain ⟨v, rfl⟩ := surjective_unitNullToF1 n L'
  have hvK : v ∈ K := hL'C
  have hfe : bilinForm n F.e v.1 ≠ 0 := hK_e_ne v hvK
  have hff : bilinForm n F.f v.1 = 0 := hK_f_eq v hvK
  have hdecomp := F.decomp_eq v.1
  rw [hff, zero_smul, zero_add] at hdecomp
  dsimp only [M] at hML'
  have hML'' : unitNullToF1 v ∈ QuadricAtInfinity (F.schubertMap (t • s)) :=
    (mem_quadricAtInfinity_comm _ _).mp hML'
  rw [F.schubertMap_eq_mk, unitNullToF1_mem_quadricAtInfinity_mk_iff,
    F.schubertVec_def] at hML''
  have hrel : -(1 / 2 : ℝ) * t ^ 2 * bilinForm n F.e v.1 +
      t * bilinForm n s.1 (F.projLorentz v.1).1 = 0 := by
    have h1 := hML''
    conv_lhs at h1 => rw [hdecomp]
    simp only [Submodule.coe_smul, quadForm_smul, hqs, mul_one,
      map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      F.bilinForm_e_f, F.bilinForm_f_f, F.bilinForm_of_mem_f s.2,
      F.bilinForm_e_of_mem (F.projLorentz v.1).2, F.bilinForm_f_of_mem (F.projLorentz v.1).2] at h1
    linarith
  have hψv : ψ v = t := by
    dsimp only [ψ]
    have hmul : 2 * bilinForm n s.1 (F.projLorentz v.1).1 = t * bilinForm n F.e v.1 := by
      apply mul_left_cancel₀ ht_ne
      linarith
    rw [← mul_div_assoc, hmul, mul_div_cancel_right₀ t hfe]
  have hle : t ≤ R := hψv ▸ hR (ψ v) ⟨v, hvK, rfl⟩
  dsimp only [t] at hle
  linarith [le_max_left R 0]

/-- Existence form of **Lemma 7** (`\label{lem:L1}`, `main.tex`, L525–534):
for any opposite lines $L, \hat{L} \in \mathrm{F}_1$ and any compact subset
$C \subseteq Q_{\hat{L}} \cap L^{\mathrm{opp}}$, there exists
$M \in L^{\mathrm{opp}} \cap \hat{L}^{\mathrm{opp}}$ with $M \notin \mathrm{Th}(C)$. -/
theorem lem_L1_exists_mem_oppositeCell_not_mem_thickening {n : ℕ} {L Lhat : F1 n}
    (hopp : AreOpposite L Lhat) {C : Set (F1 n)}
    (hC_sub : C ⊆ QuadricAtInfinity Lhat ∩ OppositeCell L) (hC : IsCompact C) :
    ∃ M ∈ OppositeCell L, M ∈ OppositeCell Lhat ∧ M ∉ thickening C := by
  obtain ⟨F, rfl, rfl⟩ := exists_oppositeFrame_of_areOpposite hopp
  obtain ⟨M, hM_hyp, hM_opp_Lhat, hM_not⟩ :=
    F.exists_mem_orthoHyperplane_not_mem_thickening hC_sub hC
  exact ⟨M, F.orthoHyperplane_subset_oppositeCell hM_hyp, hM_opp_Lhat, hM_not⟩

/-- **Lemma 7** (`\label{lem:L1}`, `main.tex`, L525–534): For any two opposite lines
$L, \hat{L} \in \mathrm{F}_1$ and each compact subset
$C \subseteq Q_{\hat{L}} \cap L^{\mathrm{opp}}$, the intersection
$\mathrm{Th}(C) \cap L^{\mathrm{opp}}$ is a proper subset of $L^{\mathrm{opp}}$. -/
theorem lem_L1_thickening_inter_opp_ssubset {n : ℕ} {L Lhat : F1 n}
    (hopp : AreOpposite L Lhat) {C : Set (F1 n)}
    (hC_sub : C ⊆ QuadricAtInfinity Lhat ∩ OppositeCell L) (hC : IsCompact C) :
    thickening C ∩ OppositeCell L ⊂ OppositeCell L := by
  refine ⟨inter_subset_right, ?_⟩
  obtain ⟨M, hML, _, hM_not⟩ :=
    lem_L1_exists_mem_oppositeCell_not_mem_thickening hopp hC_sub hC
  exact fun h ↦ hM_not (h hML).1

/-- Stronger existence form of **Lemma 8** (`\label{lem:L3}`, `main.tex`, L537–543):
for each compact $C \subseteq Q_L \setminus \{L\}$, there exists $M \in L^{\mathrm{opp}}$ such
that $M \notin \mathrm{Th}(C)$. -/
theorem lem_L3_exists_mem_oppositeCell_not_mem_thickening {n : ℕ} (L : F1 n) {C : Set (F1 n)}
    (hC_sub : C ⊆ QuadricAtInfinity L \ {L}) (hC : IsCompact C) :
    ∃ M ∈ OppositeCell L, M ∉ thickening C := by
  have hLC : L ∉ C := fun hL ↦ (hC_sub hL).2 rfl
  obtain ⟨L_inf, hL_inf, hdisj⟩ :=
    lem_L2_exists_opposite_ellipsoid_subset_of_isOpen L hC.isClosed.isOpen_compl hLC
  rw [mem_oppositeCell_iff] at hL_inf
  have hopp : AreOpposite L_inf L := (areOpposite_comm L L_inf).mp hL_inf
  have hC_sub' : C ⊆ QuadricAtInfinity L ∩ OppositeCell L_inf := by
    intro L' hL'
    have hQL : L' ∈ QuadricAtInfinity L := (hC_sub hL').1
    refine ⟨hQL, ?_⟩
    rw [mem_oppositeCell_iff_not_mem_quadricAtInfinity]
    intro hQL_inf
    have hE : L' ∈ ConicIntersection L L_inf :=
      (mem_conicIntersection_iff L L_inf L').mpr ⟨hQL, hQL_inf⟩
    exact hdisj hE hL'
  obtain ⟨M, _, hML, hM_not⟩ :=
    lem_L1_exists_mem_oppositeCell_not_mem_thickening hopp hC_sub' hC
  exact ⟨M, hML, hM_not⟩

/-- **Lemma 8** (`\label{lem:L3}`, `main.tex`, L537–543): For each compact
$C \subseteq Q_L \setminus \{L\}$, the thickening $\mathrm{Th}(C)$ is a proper subset of
$\mathrm{F}_1$. -/
theorem lem_L3_thickening_ssubset_univ {n : ℕ} (L : F1 n) {C : Set (F1 n)}
    (hC_sub : C ⊆ QuadricAtInfinity L \ {L}) (hC : IsCompact C) :
    thickening C ⊂ Set.univ := by
  refine ⟨subset_univ _, ?_⟩
  obtain ⟨M, _, hM_not⟩ := lem_L3_exists_mem_oppositeCell_not_mem_thickening L hC_sub hC
  exact fun h ↦ hM_not (h trivial)

/-- Non-universality form of **Lemma 8** (`\label{lem:L3}`, `main.tex`, L537–543):
for each compact $C \subseteq Q_L \setminus \{L\}$, $\mathrm{Th}(C) \ne \mathrm{F}_1$. -/
theorem lem_L3_thickening_ne_univ {n : ℕ} (L : F1 n) {C : Set (F1 n)}
    (hC_sub : C ⊆ QuadricAtInfinity L \ {L}) (hC : IsCompact C) :
    thickening C ≠ Set.univ :=
  (lem_L3_thickening_ssubset_univ L hC_sub hC).ne

end Papers.arxiv_2301_03707
