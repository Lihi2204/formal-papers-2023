module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiming Jiang, Johann A. Gagnon-Bartsch,
   Terence P. Speed, "Building A Theoretical Foundation for Combining Negative Controls and
   Replicates", arXiv:2310.01918 (v2), https://arxiv.org/abs/2310.01918. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_01918.PrpsCounterexampleHelpers
public import Papers.arxiv_2310_01918.Theorem5

import all Papers.arxiv_2310_01918.Model

/-!
# PRPS Counterexample Model for Full-`W` `hW_cond1` (`λ_M(W) = O(λ_{m,r})`)

Defines the deterministic and Rademacher model dimensions, matrices (`wCeMpr`, `wCeMrrMat`,
`wCeAa`, `wCeW0`, `wCeW`, `wCeAlpha`, `wCeEps0`, `wCeY0`), and Gram/eigenvalue identities
used in `PrpsWCond1Tail.lean` and `PrpsWCond1Counterexample.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2310_01918

section ModelAPI
private lemma onesCol_eq (m : ℕ) : onesCol m = Matrix.of fun _ _ ↦ (1 : ℝ) := rfl
private lemma repProj_eq {m s : ℕ} (M : Matrix (Fin m) (Fin s) ℝ) :
    repProj M = M * (Mᵀ * M)⁻¹ * Mᵀ := rfl
private lemma repPerp_eq {m s : ℕ} (M : Matrix (Fin m) (Fin s) ℝ) :
    repPerp M = 1 - repProj M := rfl
private lemma lambdaMinWithin_eq {m s k : ℕ} (hk : 0 < k) {M : Matrix (Fin m) (Fin s) ℝ}
    (hM : IsMappingMatrix M) (W : Matrix (Fin m) (Fin k) ℝ) : lambdaMinWithin hk hM W =
      let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      (posSemidef_transpose_mul_mul (repPerp_posSemidef hM) W).isHermitian.minEigenvalue := rfl
end ModelAPI

/-! ### 1. PRPS Model Dimensions, Matrices, and Deterministic Identities -/

section WCond1Model

/-- Pseudo-sample count `s_pr(q) = q + 2`. -/
abbrev wCeSpr (q : ℕ) : ℕ := q + 2
lemma wCeSpr_def (q : ℕ) : wCeSpr q = q + 2 := by rfl
/-- Pseudo-assay count `m_pa(q) = 2 * s_pr(q) = 2 * (q + 2)`. -/
abbrev wCeMpa (q : ℕ) : ℕ := 2 * wCeSpr q
lemma wCeMpa_def (q : ℕ) : wCeMpa q = 2 * wCeSpr q := by rfl
/-- Real replicated sample count `s_rr(q) = 2 * (q + 2)`. -/
abbrev wCeSrr (q : ℕ) : ℕ := 2 * (q + 2)
lemma wCeSrr_def (q : ℕ) : wCeSrr q = 2 * (q + 2) := by rfl
/-- Real replicated assays count `m_rr(q) = 2 * s_rr(q) = 4 * (q + 2)`. -/
abbrev wCeMrr (q : ℕ) : ℕ := 2 * wCeSrr q
lemma wCeMrr_def (q : ℕ) : wCeMrr q = 2 * wCeSrr q := by rfl
/-- Non-replicated assay count `s_nr(q) = 4 * (q + 2)`. -/
abbrev wCeSnr (q : ℕ) : ℕ := 4 * (q + 2)
lemma wCeSnr_def (q : ℕ) : wCeSnr q = 4 * (q + 2) := by rfl
/-- Negative-control genes `n_c(q) = 16 * (q + 2)^4`. -/
abbrev wCeNc (q : ℕ) : ℕ := 16 * (q + 2) ^ 4
lemma wCeNc_def (q : ℕ) : wCeNc q = 16 * (q + 2) ^ 4 := by rfl
/-- Non-control genes `n_d(q) = 16 * (q + 2)^4`. -/
abbrev wCeNd (q : ℕ) : ℕ := 16 * (q + 2) ^ 4
lemma wCeNd_def (q : ℕ) : wCeNd q = 16 * (q + 2) ^ 4 := by rfl
/-- Total genes `n(q) = 32 * (q + 2)^4`. -/
abbrev wCeN (q : ℕ) : ℕ := wCeNc q + wCeNd q
lemma wCeN_def (q : ℕ) : wCeN q = wCeNc q + wCeNd q := by rfl

lemma wCeNc_le_N (q : ℕ) : wCeNc q ≤ wCeN q := Nat.le_add_right _ _
lemma wCe_two_mpa_le_snr (q : ℕ) : 2 * wCeMpa q ≤ wCeSnr q := by
  dsimp only [wCeMpa, wCeSpr, wCeSnr]; omega

/-- Replicated within-sample eigenvalue scale `λ_{m,r}(q) = (q + 2)^12`. -/
noncomputable def wCeLam (q : ℕ) : ℝ := (q + 2 : ℝ) ^ 12
lemma wCeLam_def (q : ℕ) : wCeLam q = (q + 2 : ℝ) ^ 12 := by rfl

/-- Divergent non-replicated amplitude `H(q) = (q + 2)^16`. -/
noncomputable def wCeH (q : ℕ) : ℝ := (q + 2 : ℝ) ^ 16
lemma wCeH_def (q : ℕ) : wCeH q = (q + 2 : ℝ) ^ 16 := by rfl

/-- Pseudo-assay mapping matrix `M_pr(q)`. -/
def wCeMpr (q : ℕ) : Matrix (Fin (wCeMpa q)) (Fin (wCeSpr q)) ℝ := pairMap (wCeSpr q)
lemma wCeMpr_def (q : ℕ) : wCeMpr q = pairMap (wCeSpr q) := by rfl

/-- Real replicated mapping matrix `M_rr(q)`. -/
def wCeMrrMat (q : ℕ) : Matrix (Fin (wCeMrr q)) (Fin (wCeSrr q)) ℝ := pairMap (wCeSrr q)
lemma wCeMrrMat_def (q : ℕ) : wCeMrrMat q = pairMap (wCeSrr q) := by rfl

/-- Disjoint-pair PRPS averaging matrix `A_a(q)`. -/
noncomputable def wCeAa (q : ℕ) : Matrix (Fin (wCeMpa q)) (Fin (wCeMrr q + wCeSnr q)) ℝ :=
  disjointPairAa (wCeMpa q) (wCeMrr q) (wCeSnr q)
lemma wCeAa_def (q : ℕ) : wCeAa q = disjointPairAa (wCeMpa q) (wCeMrr q) (wCeSnr q) := by rfl

/-- Initial covariate matrix `W_0(q) : Matrix (Fin (m_rr + s_nr)) (Fin 2) ℝ`:
column 0 has `±√(2 (q+2)^11)` on the first `2(q+2)` rows and `±H(q)` on the last `s_nr` rows;
column 1 has `±√((q+2)^11 / 2)` on rows `2(q+2) .. 4(q+2) - 1`. -/
noncomputable def wCeW0 (q : ℕ) : Matrix (Fin (wCeMrr q + wCeSnr q)) (Fin 2) ℝ :=
  Matrix.of fun i a ↦
    let c₀ := Real.sqrt (2 * (q + 2 : ℝ) ^ 11)
    let c₁ := Real.sqrt ((q + 2 : ℝ) ^ 11 / 2)
    if a.1 = 0 then
      if i.1 < 2 * (q + 2) then if i.1 % 2 = 0 then c₀ else -c₀
      else if i.1 < 4 * (q + 2) then 0
      else if i.1 % 2 = 0 then wCeH q else -wCeH q
    else
      if 2 * (q + 2) ≤ i.1 ∧ i.1 < 4 * (q + 2) then
        if i.1 % 2 = 0 then c₁ else -c₁
      else 0

lemma wCeW0_apply (q : ℕ) (i : Fin (wCeMrr q + wCeSnr q)) (a : Fin 2) :
    wCeW0 q i a =
      let c₀ := Real.sqrt (2 * (q + 2 : ℝ) ^ 11)
      let c₁ := Real.sqrt ((q + 2 : ℝ) ^ 11 / 2)
      if a.1 = 0 then
        if i.1 < 2 * (q + 2) then if i.1 % 2 = 0 then c₀ else -c₀
        else if i.1 < 4 * (q + 2) then 0
        else if i.1 % 2 = 0 then wCeH q else -wCeH q
      else
        if 2 * (q + 2) ≤ i.1 ∧ i.1 < 4 * (q + 2) then
          if i.1 % 2 = 0 then c₁ else -c₁
        else 0 := by rfl

/-- Combined PRPS factor matrix `W(q) = prpsStack (A_a q) (W_0 q)`. -/
noncomputable def wCeW (q : ℕ) : Matrix (Fin ((wCeMpa q + wCeMrr q) + wCeSnr q)) (Fin 2) ℝ :=
  prpsStack (wCeAa q) (wCeW0 q)
lemma wCeW_def (q : ℕ) : wCeW q = prpsStack (wCeAa q) (wCeW0 q) := by rfl

/-- Orthonormal unit vector `v₀(q)` along column `0` of `W_r(q)`. -/
noncomputable def wCeV0 (q : ℕ) (i : Fin (wCeMpa q + wCeMrr q)) : ℝ :=
  if wCeMpa q ≤ i.1 ∧ i.1 < wCeMpa q + 2 * (q + 2) then
    if i.1 % 2 = 0 then (Real.sqrt (2 * (q + 2 : ℝ)))⁻¹ else -(Real.sqrt (2 * (q + 2 : ℝ)))⁻¹
  else 0
lemma wCeV0_apply (q : ℕ) (i : Fin (wCeMpa q + wCeMrr q)) :
    wCeV0 q i = if wCeMpa q ≤ i.1 ∧ i.1 < wCeMpa q + 2 * (q + 2) then
      if i.1 % 2 = 0 then (Real.sqrt (2 * (q + 2 : ℝ)))⁻¹ else -(Real.sqrt (2 * (q + 2 : ℝ)))⁻¹
    else 0 := by rfl

/-- Orthonormal unit vector `v₁(q)` along column `1` of `W_r(q)`. -/
noncomputable def wCeV1 (q : ℕ) (i : Fin (wCeMpa q + wCeMrr q)) : ℝ :=
  if wCeMpa q + 2 * (q + 2) ≤ i.1 then
    if i.1 % 2 = 0 then (Real.sqrt (2 * (q + 2 : ℝ)))⁻¹ else -(Real.sqrt (2 * (q + 2 : ℝ)))⁻¹
  else 0
lemma wCeV1_apply (q : ℕ) (i : Fin (wCeMpa q + wCeMrr q)) :
    wCeV1 q i = if wCeMpa q + 2 * (q + 2) ≤ i.1 then
      if i.1 % 2 = 0 then (Real.sqrt (2 * (q + 2 : ℝ)))⁻¹ else -(Real.sqrt (2 * (q + 2 : ℝ)))⁻¹
    else 0 := by rfl

/-- Rademacher factor loadings `α(q) : 2 × n(q)` on slice `0`. -/
def wCeAlpha (q : ℕ) (ω : RademacherArraySpace) : Matrix (Fin 2) (Fin (wCeN q)) ℝ :=
  rademacherMatrixSlice 0 2 (wCeN q) ω
lemma wCeAlpha_def (q : ℕ) (ω : RademacherArraySpace) :
    wCeAlpha q ω = rademacherMatrixSlice 0 2 (wCeN q) ω := by rfl
@[simp] lemma wCeAlpha_apply (q : ℕ) (ω : RademacherArraySpace) (a : Fin 2)
    (j : Fin (wCeN q)) : wCeAlpha q ω a j = ω (0, a.1, j.1) := by
  rw [wCeAlpha_def, rademacherMatrixSlice_apply]

/-- Rademacher error matrix `ε₀(q) : m₀(q) × n(q)` on slice `1`. -/
def wCeEps0 (q : ℕ) (ω : RademacherArraySpace) :
    Matrix (Fin (wCeMrr q + wCeSnr q)) (Fin (wCeN q)) ℝ :=
  rademacherMatrixSlice 1 (wCeMrr q + wCeSnr q) (wCeN q) ω
lemma wCeEps0_def (q : ℕ) (ω : RademacherArraySpace) :
    wCeEps0 q ω = rademacherMatrixSlice 1 (wCeMrr q + wCeSnr q) (wCeN q) ω := by rfl
@[simp] lemma wCeEps0_apply (q : ℕ) (ω : RademacherArraySpace) (i : Fin (wCeMrr q + wCeSnr q))
    (j : Fin (wCeN q)) : wCeEps0 q ω i j = ω (1, i.1, j.1) := by
  rw [wCeEps0_def, rademacherMatrixSlice_apply]

/-- Initial PRPS data `Y₀(q) = W₀(q) α(q) + ε₀(q)` (`μ = 0, β = 0`). -/
noncomputable def wCeY0 (q : ℕ) (ω : RademacherArraySpace) :
    Matrix (Fin (wCeMrr q + wCeSnr q)) (Fin (wCeN q)) ℝ :=
  wCeW0 q * wCeAlpha q ω + wCeEps0 q ω
lemma wCeY0_def (q : ℕ) (ω : RademacherArraySpace) :
    wCeY0 q ω = wCeW0 q * wCeAlpha q ω + wCeEps0 q ω := by rfl

private lemma sum_fin_pairs {m : ℕ} (f : Fin (2 * m) → ℝ) :
    ∑ i : Fin (2 * m), f i = ∑ r : Fin m, (f ⟨2 * r.1, by omega⟩ + f ⟨2 * r.1 + 1, by omega⟩) :=
  by
  induction m with
  | zero => simp
  | succ m ih =>
    change ∑ i : Fin ((2 * m + 1) + 1), f i = _
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      show (∑ i : Fin (2 * m), f i.castSucc.castSucc) =
        ∑ r : Fin m, (f ⟨2 * r.1, by omega⟩ + f ⟨2 * r.1 + 1, by omega⟩) from
        ih fun i ↦ f i.castSucc.castSucc,
      show (Fin.last (2 * m)).castSucc = ⟨2 * m, by omega⟩ from Fin.ext (by simp),
      show Fin.last (2 * m + 1) = (⟨2 * m + 1, by omega⟩ : Fin (2 * (m + 1))) from Fin.ext rfl]
    simp only [Fin.val_castSucc, Fin.val_last, add_assoc]

lemma wCeAa_mul_W0 (q : ℕ) : wCeAa q * wCeW0 q = 0 := by
  ext g a
  rw [Matrix.mul_apply, Matrix.zero_apply]
  let k0 : Fin (wCeMrr q + wCeSnr q) := ⟨wCeMrr q + 2 * g.1, by
    have := g.2; dsimp [wCeMpa, wCeSpr, wCeMrr, wCeSrr, wCeSnr] at this ⊢; omega⟩
  let k1 : Fin (wCeMrr q + wCeSnr q) := ⟨wCeMrr q + (2 * g.1 + 1), by
    have := g.2; dsimp [wCeMpa, wCeSpr, wCeMrr, wCeSrr, wCeSnr] at this ⊢; omega⟩
  have hne : k0 ≠ k1 := fun h ↦ by have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
  have hterm : ∀ i : Fin (wCeMrr q + wCeSnr q), wCeAa q g i * wCeW0 q i a =
      if i = k0 ∨ i = k1 then (1 / 2 : ℝ) * wCeW0 q i a else 0 := fun i ↦ by
    rw [wCeAa, disjointPairAa_apply]
    have heq : (i.1 = wCeMrr q + 2 * g.1 ∨ i.1 = wCeMrr q + (2 * g.1 + 1)) ↔
        i = k0 ∨ i = k1 := by simp [k0, k1, Fin.ext_iff]
    simp only [heq]; split_ifs <;> ring
  simp_rw [hterm, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun i : Fin (wCeMrr q + wCeSnr q) ↦ i = k0 ∨ i = k1) =
      {k0, k1} := by ext i; simp
  rw [hfilt, Finset.sum_pair hne, ← mul_add]
  have hge0 : ¬ k0.1 < 4 * (q + 2) := by dsimp [k0, wCeMrr, wCeSrr]; omega
  have hlt0 : ¬ k0.1 < 2 * (q + 2) := by omega
  have hev0 : k0.1 % 2 = 0 := by dsimp [k0, wCeMrr, wCeSrr]; omega
  have hge1 : ¬ k1.1 < 4 * (q + 2) := by dsimp [k1, wCeMrr, wCeSrr]; omega
  have hlt1 : ¬ k1.1 < 2 * (q + 2) := by omega
  have hod1 : k1.1 % 2 = 1 := by dsimp [k1, wCeMrr, wCeSrr]; omega
  fin_cases a <;>
    simp [wCeW0, hge0, hlt0, hev0, hge1, hlt1, hod1]

lemma wCeW_apply (q : ℕ) (i : Fin ((wCeMpa q + wCeMrr q) + wCeSnr q)) (a : Fin 2) :
    wCeW q i a = if h : i.1 < wCeMpa q then 0
      else wCeW0 q ⟨i.1 - wCeMpa q, by
        have := i.2; dsimp [wCeMpa, wCeSpr, wCeMrr, wCeSrr, wCeSnr] at this ⊢; omega⟩ a := by
  rw [wCeW, prpsStack_def, prpsAssocRow_apply, stackRows_def, Matrix.submatrix_apply, id_eq,
    wCeAa_mul_W0 q]
  rcases finSumFinEquiv.surjective (Fin.cast (Nat.add_assoc (wCeMpa q) (wCeMrr q) (wCeSnr q)) i)
    with ⟨r | r, hr⟩
  · have hr1 : r.1 = i.1 := by
      have hv := congrArg Fin.val hr
      simpa [finSumFinEquiv_apply_left] using hv
    have hi : i.1 < wCeMpa q := hr1 ▸ r.2
    simp only [hi, ↓reduceDIte]
    rw [finSumFinEquiv.symm_apply_eq.mpr hr.symm, Matrix.fromRows_apply_inl]; rfl
  · have hr1 : wCeMpa q + r.1 = i.1 := by
      have hv := congrArg Fin.val hr
      simpa [finSumFinEquiv_apply_right] using hv
    have hi : ¬ i.1 < wCeMpa q := by omega
    simp only [hi, ↓reduceDIte]
    rw [finSumFinEquiv.symm_apply_eq.mpr hr.symm, Matrix.fromRows_apply_inr]
    have hsub : r = ⟨i.1 - wCeMpa q, by
        have := i.2; dsimp [wCeMpa, wCeSpr, wCeMrr, wCeSrr, wCeSnr] at this ⊢; omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hsub]

lemma firstRows_wCeW_col0 (q : ℕ) (i : Fin (wCeMpa q + wCeMrr q)) :
    firstRows (wCeW q) i 0 = 2 * (q + 2 : ℝ) ^ 6 * wCeV0 q i := by
  rw [firstRows_def, Matrix.submatrix_apply, Fin.castAdd_mk, id_eq, wCeW_apply]
  have hq : (0 : ℝ) < q + 2 := by positivity
  by_cases h1 : i.1 < wCeMpa q
  · simp [h1, wCeV0]
  · simp only [h1, ↓reduceDIte, wCeW0, Matrix.of_apply, Fin.val_zero, ↓reduceIte, wCeV0]
    have hi1 : wCeMpa q ≤ i.1 := Nat.le_of_not_lt h1
    by_cases h2 : i.1 < wCeMpa q + 2 * (q + 2)
    · have hsub : i.1 - wCeMpa q < 2 * (q + 2) := by omega
      have hmod : (i.1 - wCeMpa q) % 2 = i.1 % 2 := by dsimp [wCeMpa, wCeSpr] at hi1 ⊢; omega
      have hsq : 2 * (q + 2 : ℝ) ^ 6 * (Real.sqrt (2 * (q + 2 : ℝ)))⁻¹ =
          Real.sqrt (2 * (q + 2 : ℝ) ^ 11) := by
        rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
        have hs : Real.sqrt (2 * (q + 2 : ℝ)) * Real.sqrt (2 * (q + 2 : ℝ)) = 2 * (q + 2 : ℝ) :=
          Real.mul_self_sqrt (by positivity)
        calc 2 * (q + 2 : ℝ) ^ 11
            = 4 * (q + 2 : ℝ) ^ 12 * (2 * (q + 2 : ℝ))⁻¹ := by
              field_simp [hq.ne']; ring
          _ = 4 * (q + 2 : ℝ) ^ 12 *
                (Real.sqrt (2 * (q + 2 : ℝ)) * Real.sqrt (2 * (q + 2 : ℝ)))⁻¹ := by rw [hs]
          _ = (2 * (q + 2 : ℝ) ^ 6 * (Real.sqrt (2 * (q + 2 : ℝ)))⁻¹) *
                (2 * (q + 2 : ℝ) ^ 6 * (Real.sqrt (2 * (q + 2 : ℝ)))⁻¹) := by ring
      simp only [hsub, ↓reduceIte, hi1, h2, and_self, hmod]
      split_ifs <;> linarith
    · have hsub1 : ¬ i.1 - wCeMpa q < 2 * (q + 2) := by omega
      have hsub2 : i.1 - wCeMpa q < 4 * (q + 2) := by
        have := i.2; dsimp [wCeMpa, wCeSpr, wCeMrr, wCeSrr] at this ⊢; omega
      simp [hsub1, hsub2, h2]

lemma firstRows_wCeW_col1 (q : ℕ) (i : Fin (wCeMpa q + wCeMrr q)) :
    firstRows (wCeW q) i 1 = (q + 2 : ℝ) ^ 6 * wCeV1 q i := by
  rw [firstRows_def, Matrix.submatrix_apply, Fin.castAdd_mk, id_eq, wCeW_apply]
  have hq : (0 : ℝ) < q + 2 := by positivity
  by_cases h1 : i.1 < wCeMpa q
  · have hnot : ¬ wCeMpa q + 2 * (q + 2) ≤ i.1 := by omega
    simp [h1, wCeV1, hnot]
  · simp only [h1, ↓reduceDIte, wCeW0, Matrix.of_apply, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
      wCeV1]
    have hi1 : wCeMpa q ≤ i.1 := Nat.le_of_not_lt h1
    by_cases h2 : wCeMpa q + 2 * (q + 2) ≤ i.1
    · have hsub1 : 2 * (q + 2) ≤ i.1 - wCeMpa q := by omega
      have hsub2 : i.1 - wCeMpa q < 4 * (q + 2) := by
        have := i.2; dsimp [wCeMpa, wCeSpr, wCeMrr, wCeSrr] at this ⊢; omega
      have hmod : (i.1 - wCeMpa q) % 2 = i.1 % 2 := by dsimp [wCeMpa, wCeSpr] at hi1 ⊢; omega
      have hsq : (q + 2 : ℝ) ^ 6 * (Real.sqrt (2 * (q + 2 : ℝ)))⁻¹ =
          Real.sqrt ((q + 2 : ℝ) ^ 11 / 2) := by
        rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
        have hs : Real.sqrt (2 * (q + 2 : ℝ)) * Real.sqrt (2 * (q + 2 : ℝ)) = 2 * (q + 2 : ℝ) :=
          Real.mul_self_sqrt (by positivity)
        calc (q + 2 : ℝ) ^ 11 / 2
            = (q + 2 : ℝ) ^ 12 * (2 * (q + 2 : ℝ))⁻¹ := by
              field_simp [hq.ne']
          _ = (q + 2 : ℝ) ^ 12 *
                (Real.sqrt (2 * (q + 2 : ℝ)) * Real.sqrt (2 * (q + 2 : ℝ)))⁻¹ := by rw [hs]
          _ = ((q + 2 : ℝ) ^ 6 * (Real.sqrt (2 * (q + 2 : ℝ)))⁻¹) *
                ((q + 2 : ℝ) ^ 6 * (Real.sqrt (2 * (q + 2 : ℝ)))⁻¹) := by ring
      simp only [hsub1, hsub2, and_self, ↓reduceIte, h2, hmod]
      split_ifs <;> linarith
    · have hsub1 : ¬ (2 * (q + 2) ≤ i.1 - wCeMpa q ∧ i.1 - wCeMpa q < 4 * (q + 2)) := by omega
      simp [hsub1, h2]

lemma wCeV_orthonormal (q : ℕ) :
    wCeV0 q ⬝ᵥ wCeV0 q = 1 ∧ wCeV1 q ⬝ᵥ wCeV1 q = 1 ∧ wCeV0 q ⬝ᵥ wCeV1 q = 0 := by
  have hq : (0 : ℝ) < q + 2 := by positivity
  have hsqrt : (Real.sqrt (2 * (q + 2 : ℝ)))⁻¹ ^ 2 = (2 * (q + 2 : ℝ))⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hsum0 : wCeV0 q ⬝ᵥ wCeV0 q = 1 := by
    simp only [dotProduct, wCeV0]
    have hsplit : ∑ i : Fin (wCeMpa q + wCeMrr q),
        (if wCeMpa q ≤ i.1 ∧ i.1 < wCeMpa q + 2 * (q + 2) then
          if i.1 % 2 = 0 then (Real.sqrt (2 * (q + 2 : ℝ)))⁻¹
          else -(Real.sqrt (2 * (q + 2 : ℝ)))⁻¹
        else 0) *
        (if wCeMpa q ≤ i.1 ∧ i.1 < wCeMpa q + 2 * (q + 2) then
          if i.1 % 2 = 0 then (Real.sqrt (2 * (q + 2 : ℝ)))⁻¹
          else -(Real.sqrt (2 * (q + 2 : ℝ)))⁻¹
        else 0) =
        ∑ _r : Fin (2 * (q + 2)), (2 * (q + 2 : ℝ))⁻¹ := by
      have hpt : ∀ i : Fin (wCeMpa q + wCeMrr q),
          (if wCeMpa q ≤ i.1 ∧ i.1 < wCeMpa q + 2 * (q + 2) then
            if i.1 % 2 = 0 then (Real.sqrt (2 * (q + 2 : ℝ)))⁻¹
            else -(Real.sqrt (2 * (q + 2 : ℝ)))⁻¹
          else 0) *
          (if wCeMpa q ≤ i.1 ∧ i.1 < wCeMpa q + 2 * (q + 2) then
            if i.1 % 2 = 0 then (Real.sqrt (2 * (q + 2 : ℝ)))⁻¹
            else -(Real.sqrt (2 * (q + 2 : ℝ)))⁻¹
          else 0) =
          if wCeMpa q ≤ i.1 ∧ i.1 < wCeMpa q + 2 * (q + 2) then (2 * (q + 2 : ℝ))⁻¹ else 0 :=
        fun i ↦ by
          by_cases h : wCeMpa q ≤ i.1 ∧ i.1 < wCeMpa q + 2 * (q + 2)
          · simp only [h]; split_ifs <;> nlinarith [hsqrt]
          · simp [h]
      simp_rw [hpt, ← Finset.sum_filter]
      symm; refine Finset.sum_bij (fun r _ ↦ ⟨wCeMpa q + r.1, by
        have := r.2; dsimp [wCeMpa, wCeSpr, wCeMrr, wCeSrr] at this ⊢; omega⟩)
        (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp [wCeMpa, wCeSpr]; exact ⟨Nat.le_add_right _ _, by have := r.2; omega⟩⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i hi ↦ by
          obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hi
          exact ⟨⟨i.1 - wCeMpa q, by dsimp [wCeMpa, wCeSpr] at h2 ⊢; omega⟩,
            Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun _ _ ↦ rfl)
    rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [hq.ne']
  have hsum1 : wCeV1 q ⬝ᵥ wCeV1 q = 1 := by
    simp only [dotProduct, wCeV1]
    have hpt : ∀ i : Fin (wCeMpa q + wCeMrr q),
        (if wCeMpa q + 2 * (q + 2) ≤ i.1 then
          if i.1 % 2 = 0 then (Real.sqrt (2 * (q + 2 : ℝ)))⁻¹
          else -(Real.sqrt (2 * (q + 2 : ℝ)))⁻¹
        else 0) *
        (if wCeMpa q + 2 * (q + 2) ≤ i.1 then
          if i.1 % 2 = 0 then (Real.sqrt (2 * (q + 2 : ℝ)))⁻¹
          else -(Real.sqrt (2 * (q + 2 : ℝ)))⁻¹
        else 0) = if wCeMpa q + 2 * (q + 2) ≤ i.1 then (2 * (q + 2 : ℝ))⁻¹ else 0 :=
      fun i ↦ by
        by_cases h : wCeMpa q + 2 * (q + 2) ≤ i.1
        · simp only [h, ↓reduceIte]; split_ifs <;> nlinarith [hsqrt]
        · simp [h]
    simp_rw [hpt, ← Finset.sum_filter]
    rw [show ∑ i ∈ Finset.univ.filter (fun i : Fin (wCeMpa q + wCeMrr q) ↦
          wCeMpa q + 2 * (q + 2) ≤ i.1), (2 * (q + 2 : ℝ))⁻¹ =
        ∑ _r : Fin (2 * (q + 2)), (2 * (q + 2 : ℝ))⁻¹ from by
      symm; refine Finset.sum_bij (fun r _ ↦ ⟨wCeMpa q + 2 * (q + 2) + r.1, by
        have := r.2; dsimp [wCeMpa, wCeSpr, wCeMrr, wCeSrr] at this ⊢; omega⟩)
        (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i hi ↦ by
          have h1 := (Finset.mem_filter.mp hi).2
          have := i.2; dsimp [wCeMpa, wCeSpr, wCeMrr, wCeSrr] at this h1 ⊢
          exact ⟨⟨i.1 - (wCeMpa q + 2 * (q + 2)), by dsimp [wCeMpa, wCeSpr]; omega⟩,
            Finset.mem_univ _, Fin.ext (by dsimp [wCeMpa, wCeSpr]; omega)⟩)
        (fun _ _ ↦ rfl)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [hq.ne']
  have hsum01 : wCeV0 q ⬝ᵥ wCeV1 q = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    dsimp only [wCeV0, wCeV1]
    by_cases h : wCeMpa q + 2 * (q + 2) ≤ i.1
    · have hnot : ¬ (wCeMpa q ≤ i.1 ∧ i.1 < wCeMpa q + 2 * (q + 2)) := by omega
      simp [hnot]
    · simp [h]
  exact ⟨hsum0, hsum1, hsum01⟩

lemma wCeMr_transpose_mul_Wr (q : ℕ) :
    (prpsMr (wCeMpr q) (wCeMrrMat q))ᵀ * firstRows (wCeW q) = 0 := by
  ext h a
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp_rw [Matrix.transpose_apply, prpsMr_def, blockDiag_def, Matrix.submatrix_apply]
  obtain ⟨h1 | h2, rfl⟩ := finSumFinEquiv.surjective h
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨i1 | i2, rfl⟩ := finSumFinEquiv.surjective i
    · have hi : (finSumFinEquiv (Sum.inl i1) : Fin (wCeMpa q + wCeMrr q)).1 < wCeMpa q := by
        simp [finSumFinEquiv_apply_left]
      have h0 : firstRows (wCeW q) (finSumFinEquiv (Sum.inl i1)) a = 0 := by
        fin_cases a
        · change firstRows (wCeW q) (finSumFinEquiv (Sum.inl i1)) 0 = 0
          rw [firstRows_wCeW_col0]; dsimp only [wCeV0]
          simp
        · change firstRows (wCeW q) (finSumFinEquiv (Sum.inl i1)) 1 = 0
          rw [firstRows_wCeW_col1]; dsimp only [wCeV1]
          simp [not_le.mpr (lt_of_lt_of_le i1.2 (Nat.le_add_right _ _))]
      rw [h0, mul_zero]
    · simp_rw [Equiv.symm_apply_apply]; simp
  · have hsplit : ∀ f : Fin (wCeMpa q + wCeMrr q) → ℝ,
        ∑ i : Fin (wCeMpa q + wCeMrr q), f i =
          (∑ i1 : Fin (wCeMpa q), f (finSumFinEquiv (Sum.inl i1))) +
          (∑ i2 : Fin (wCeMrr q), f (finSumFinEquiv (Sum.inr i2))) := fun f ↦ by
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    rw [hsplit]
    have hL : ∑ i1 : Fin (wCeMpa q),
        Matrix.fromBlocks (wCeMpr q) 0 0 (wCeMrrMat q)
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i1)))
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr h2))) *
          firstRows (wCeW q) (finSumFinEquiv (Sum.inl i1)) a = 0 :=
      Finset.sum_eq_zero fun i1 _ ↦ by simp_rw [Equiv.symm_apply_apply]; simp
    rw [hL, zero_add]
    have hR : ∑ i2 : Fin (wCeMrr q),
        Matrix.fromBlocks (wCeMpr q) 0 0 (wCeMrrMat q)
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i2)))
          (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr h2))) *
          firstRows (wCeW q) (finSumFinEquiv (Sum.inr i2)) a =
        ∑ r : Fin (2 * (q + 2)),
          (wCeMrrMat q ⟨2 * r.1, by dsimp [wCeMrr, wCeSrr]; omega⟩ h2 *
              firstRows (wCeW q) ⟨wCeMpa q + 2 * r.1, by
                dsimp [wCeMpa, wCeSpr, wCeMrr, wCeSrr]; omega⟩ a +
            wCeMrrMat q ⟨2 * r.1 + 1, by dsimp [wCeMrr, wCeSrr]; omega⟩ h2 *
              firstRows (wCeW q) ⟨wCeMpa q + (2 * r.1 + 1), by
                dsimp [wCeMpa, wCeSpr, wCeMrr, wCeSrr]; omega⟩ a) := by
      have hcast : ∀ i2 : Fin (wCeMrr q),
          finSumFinEquiv (Sum.inr i2) = (⟨wCeMpa q + i2.1, by omega⟩ :
            Fin (wCeMpa q + wCeMrr q)) := fun i2 ↦ Fin.ext (by simp)
      simp_rw [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂, hcast]
      exact sum_fin_pairs (m := 2 * (q + 2)) fun i2 : Fin (wCeMrr q) ↦
        wCeMrrMat q i2 h2 * firstRows (wCeW q) ⟨wCeMpa q + i2.1, by omega⟩ a
    rw [hR]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [wCeMrrMat, pairMap_apply, pairMap_apply]
    have heq : (⟨(2 * r.1) / 2, by dsimp [wCeSrr]; omega⟩ : Fin (wCeSrr q)) =
        ⟨(2 * r.1 + 1) / 2, by dsimp [wCeSrr]; omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]
    split_ifs with hr
    · have hpair : firstRows (wCeW q) ⟨wCeMpa q + 2 * r.1, by
            dsimp [wCeMpa, wCeSpr, wCeMrr, wCeSrr]; omega⟩ a +
          firstRows (wCeW q) ⟨wCeMpa q + (2 * r.1 + 1), by
            dsimp [wCeMpa, wCeSpr, wCeMrr, wCeSrr]; omega⟩ a = 0 := by
        have hev : (wCeMpa q + 2 * r.1) % 2 = 0 := by dsimp [wCeMpa, wCeSpr]; omega
        have hod : ¬ (wCeMpa q + (2 * r.1 + 1)) % 2 = 0 := by dsimp [wCeMpa, wCeSpr]; omega
        fin_cases a
        · change firstRows (wCeW q) ⟨wCeMpa q + 2 * r.1, _⟩ 0 +
              firstRows (wCeW q) ⟨wCeMpa q + (2 * r.1 + 1), _⟩ 0 = 0
          rw [firstRows_wCeW_col0, firstRows_wCeW_col0]
          dsimp only [wCeV0]
          by_cases hlt : r.1 < q + 2
          · have ha1 : wCeMpa q ≤ wCeMpa q + 2 * r.1 := Nat.le_add_right _ _
            have ha2 : wCeMpa q + 2 * r.1 < wCeMpa q + 2 * (q + 2) := by
              dsimp [wCeMpa, wCeSpr]; omega
            have hb1 : wCeMpa q ≤ wCeMpa q + (2 * r.1 + 1) := Nat.le_add_right _ _
            have hb2 : wCeMpa q + (2 * r.1 + 1) < wCeMpa q + 2 * (q + 2) := by
              dsimp [wCeMpa, wCeSpr]; omega
            simp only [ha1, ha2, hb1, hb2, hev, hod, and_self, ite_true, ite_false]; ring
          · have ha : ¬ (wCeMpa q ≤ wCeMpa q + 2 * r.1 ∧
                wCeMpa q + 2 * r.1 < wCeMpa q + 2 * (q + 2)) := by
              dsimp [wCeMpa, wCeSpr]; omega
            have hb : ¬ (wCeMpa q ≤ wCeMpa q + (2 * r.1 + 1) ∧
                wCeMpa q + (2 * r.1 + 1) < wCeMpa q + 2 * (q + 2)) := by
              dsimp [wCeMpa, wCeSpr]; omega
            simp only [ha, hb, ite_false]; ring
        · change firstRows (wCeW q) ⟨wCeMpa q + 2 * r.1, _⟩ 1 +
              firstRows (wCeW q) ⟨wCeMpa q + (2 * r.1 + 1), _⟩ 1 = 0
          rw [firstRows_wCeW_col1, firstRows_wCeW_col1]
          dsimp only [wCeV1]
          by_cases hge : q + 2 ≤ r.1
          · have ha : wCeMpa q + 2 * (q + 2) ≤ wCeMpa q + 2 * r.1 := by
              dsimp [wCeMpa, wCeSpr]; omega
            have hb : wCeMpa q + 2 * (q + 2) ≤ wCeMpa q + (2 * r.1 + 1) := by
              dsimp [wCeMpa, wCeSpr]; omega
            simp only [ha, hb, hev, hod, ite_true, ite_false]; ring
          · have ha : ¬ wCeMpa q + 2 * (q + 2) ≤ wCeMpa q + 2 * r.1 := by
              dsimp [wCeMpa, wCeSpr]; omega
            have hb : ¬ wCeMpa q + 2 * (q + 2) ≤ wCeMpa q + (2 * r.1 + 1) := by
              dsimp [wCeMpa, wCeSpr]; omega
            simp only [ha, hb, ite_false]; ring
      linarith
    · simp

lemma onesCol_transpose_mul_wCeW (q : ℕ) :
    (onesCol ((wCeMpa q + wCeMrr q) + wCeSnr q))ᵀ * wCeW q = 0 := by
  ext z a
  fin_cases z
  change ∑ i : Fin ((wCeMpa q + wCeMrr q) + wCeSnr q),
      (onesCol ((wCeMpa q + wCeMrr q) + wCeSnr q))ᵀ 0 i * wCeW q i a = 0
  have h1 : ∀ i, (onesCol ((wCeMpa q + wCeMrr q) + wCeSnr q))ᵀ 0 i * wCeW q i a =
      wCeW q i a := fun i ↦ by simp [onesCol_eq]
  simp_rw [h1]
  have heq : (wCeMpa q + wCeMrr q) + wCeSnr q = 2 * (5 * (q + 2)) := by
    dsimp [wCeMpa, wCeSpr, wCeMrr, wCeSrr, wCeSnr]; omega
  rw [← (finCongr heq).symm.sum_comp, sum_fin_pairs]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  simp only [finCongr_symm, finCongr_apply, Fin.cast_mk]
  rw [wCeW_apply, wCeW_apply]
  by_cases hlt : r.1 < q + 2
  · simp [show 2 * r.1 < wCeMpa q by dsimp [wCeMpa, wCeSpr]; omega,
      show 2 * r.1 + 1 < wCeMpa q by dsimp [wCeMpa, wCeSpr]; omega]
  · have hnot0 : ¬ 2 * r.1 < wCeMpa q := by dsimp [wCeMpa, wCeSpr]; omega
    have hnot1 : ¬ 2 * r.1 + 1 < wCeMpa q := by dsimp [wCeMpa, wCeSpr]; omega
    dsimp only; simp only [hnot0, hnot1, ↓reduceDIte, wCeW0, Matrix.of_apply]
    have hmev : (2 * r.1 - wCeMpa q) % 2 = 0 := by dsimp [wCeMpa, wCeSpr] at hnot0 ⊢; omega
    have hmod : (2 * r.1 + 1 - wCeMpa q) % 2 = 1 := by dsimp [wCeMpa, wCeSpr] at hnot0 ⊢; omega
    fin_cases a
    · by_cases hlt2 : r.1 < 2 * (q + 2)
      · simp [show 2 * r.1 - wCeMpa q < 2 * (q + 2) by dsimp [wCeMpa, wCeSpr]; omega,
          show 2 * r.1 + 1 - wCeMpa q < 2 * (q + 2) by dsimp [wCeMpa, wCeSpr]; omega, hmev, hmod]
      · by_cases hlt3 : r.1 < 3 * (q + 2)
        · simp [show ¬ 2 * r.1 - wCeMpa q < 2 * (q + 2) by dsimp [wCeMpa, wCeSpr]; omega,
            show ¬ 2 * r.1 + 1 - wCeMpa q < 2 * (q + 2) by dsimp [wCeMpa, wCeSpr]; omega,
            show 2 * r.1 - wCeMpa q < 4 * (q + 2) by dsimp [wCeMpa, wCeSpr]; omega,
            show 2 * r.1 + 1 - wCeMpa q < 4 * (q + 2) by dsimp [wCeMpa, wCeSpr]; omega]
        · simp [show ¬ 2 * r.1 - wCeMpa q < 2 * (q + 2) by dsimp [wCeMpa, wCeSpr]; omega,
            show ¬ 2 * r.1 + 1 - wCeMpa q < 2 * (q + 2) by dsimp [wCeMpa, wCeSpr]; omega,
            show ¬ 2 * r.1 - wCeMpa q < 4 * (q + 2) by dsimp [wCeMpa, wCeSpr]; omega,
            show ¬ 2 * r.1 + 1 - wCeMpa q < 4 * (q + 2) by dsimp [wCeMpa, wCeSpr]; omega,
            hmev, hmod]
    · by_cases hrng : 2 * (q + 2) ≤ r.1 ∧ r.1 < 3 * (q + 2)
      · simp [show 2 * (q + 2) ≤ 2 * r.1 - wCeMpa q ∧
            2 * r.1 - wCeMpa q < 4 * (q + 2) by dsimp [wCeMpa, wCeSpr]; omega,
          show 2 * (q + 2) ≤ 2 * r.1 + 1 - wCeMpa q ∧
            2 * r.1 + 1 - wCeMpa q < 4 * (q + 2) by dsimp [wCeMpa, wCeSpr]; omega, hmev, hmod]
      · simp [show ¬ (2 * (q + 2) ≤ 2 * r.1 - wCeMpa q ∧
            2 * r.1 - wCeMpa q < 4 * (q + 2)) by dsimp [wCeMpa, wCeSpr]; omega,
          show ¬ (2 * (q + 2) ≤ 2 * r.1 + 1 - wCeMpa q ∧
            2 * r.1 + 1 - wCeMpa q < 4 * (q + 2)) by dsimp [wCeMpa, wCeSpr]; omega]

lemma wCeWr_gram (q : ℕ) :
    (firstRows (wCeW q))ᵀ * firstRows (wCeW q) =
      Matrix.diagonal ![4 * wCeLam q, wCeLam q] := by
  obtain ⟨hv0, hv1, hv01⟩ := wCeV_orthonormal q
  have hcol0 : ∀ i, firstRows (wCeW q) i 0 = 2 * (q + 2 : ℝ) ^ 6 * wCeV0 q i :=
    firstRows_wCeW_col0 q
  have hcol1 : ∀ i, firstRows (wCeW q) i 1 = (q + 2 : ℝ) ^ 6 * wCeV1 q i :=
    firstRows_wCeW_col1 q
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.mk_zero,
      Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  · change ∑ i, firstRows (wCeW q) i 0 * firstRows (wCeW q) i 0 = 4 * wCeLam q
    simp_rw [hcol0, show ∀ i, (2 * (q + 2 : ℝ) ^ 6 * wCeV0 q i) *
        (2 * (q + 2 : ℝ) ^ 6 * wCeV0 q i) =
        4 * wCeLam q * (wCeV0 q i * wCeV0 q i) by intro i; rw [wCeLam]; ring,
      ← Finset.mul_sum]
    change 4 * wCeLam q * (wCeV0 q ⬝ᵥ wCeV0 q) = _; rw [hv0, mul_one]
  · change ∑ i, firstRows (wCeW q) i 0 * firstRows (wCeW q) i 1 = 0
    simp_rw [hcol0, hcol1, show ∀ i, (2 * (q + 2 : ℝ) ^ 6 * wCeV0 q i) *
        ((q + 2 : ℝ) ^ 6 * wCeV1 q i) =
        2 * (q + 2 : ℝ) ^ 12 * (wCeV0 q i * wCeV1 q i) by intro i; ring, ← Finset.mul_sum]
    change 2 * (q + 2 : ℝ) ^ 12 * (wCeV0 q ⬝ᵥ wCeV1 q) = _; rw [hv01, mul_zero]
  · change ∑ i, firstRows (wCeW q) i 1 * firstRows (wCeW q) i 0 = 0
    simp_rw [hcol0, hcol1, show ∀ i, ((q + 2 : ℝ) ^ 6 * wCeV1 q i) *
        (2 * (q + 2 : ℝ) ^ 6 * wCeV0 q i) =
        2 * (q + 2 : ℝ) ^ 12 * (wCeV0 q i * wCeV1 q i) by intro i; ring, ← Finset.mul_sum]
    change 2 * (q + 2 : ℝ) ^ 12 * (wCeV0 q ⬝ᵥ wCeV1 q) = _; rw [hv01, mul_zero]
  · change ∑ i, firstRows (wCeW q) i 1 * firstRows (wCeW q) i 1 = wCeLam q
    simp_rw [hcol1, show ∀ i, ((q + 2 : ℝ) ^ 6 * wCeV1 q i) *
        ((q + 2 : ℝ) ^ 6 * wCeV1 q i) = wCeLam q * (wCeV1 q i * wCeV1 q i) by
      intro i; rw [wCeLam]; ring, ← Finset.mul_sum]
    change wCeLam q * (wCeV1 q ⬝ᵥ wCeV1 q) = _; rw [hv1, mul_one]

lemma wCeW_gram (q : ℕ) :
    (wCeW q)ᵀ * wCeW q =
      Matrix.diagonal ![4 * wCeLam q + (wCeSnr q : ℝ) * (wCeH q) ^ 2, wCeLam q] := by
  have hsplit : ∀ f : Fin ((wCeMpa q + wCeMrr q) + wCeSnr q) → ℝ,
      ∑ i, f i = (∑ i : Fin (wCeMpa q + wCeMrr q), f (Fin.castAdd (wCeSnr q) i)) +
        (∑ j : Fin (wCeSnr q), f (Fin.natAdd (wCeMpa q + wCeMrr q) j)) := fun f ↦
    Fin.sum_univ_add f
  have hbot : ∀ (j : Fin (wCeSnr q)) (a : Fin 2),
      wCeW q (Fin.natAdd (wCeMpa q + wCeMrr q) j) a =
        if a = 0 then if j.1 % 2 = 0 then wCeH q else -wCeH q else 0 := fun j a ↦ by
    rw [wCeW_apply]
    have hnot : ¬ (wCeMpa q + wCeMrr q + j.1) < wCeMpa q := by omega
    simp only [Fin.val_natAdd, hnot, ↓reduceDIte, wCeW0, Matrix.of_apply]
    have hge1 : ¬ (wCeMpa q + wCeMrr q + j.1 - wCeMpa q) < 2 * (q + 2) := by
      dsimp [wCeMrr, wCeSrr]; omega
    have hge2 : ¬ (wCeMpa q + wCeMrr q + j.1 - wCeMpa q) < 4 * (q + 2) := by
      dsimp [wCeMrr, wCeSrr]; omega
    have hmod : (wCeMpa q + wCeMrr q + j.1 - wCeMpa q) % 2 = j.1 % 2 := by
      dsimp [wCeMrr, wCeSrr]; omega
    fin_cases a <;> simp [hge1, hge2, hmod]
  ext a b
  rw [Matrix.mul_apply, hsplit]
  have htop : ∑ i : Fin (wCeMpa q + wCeMrr q),
      (wCeW q)ᵀ a (Fin.castAdd (wCeSnr q) i) * wCeW q (Fin.castAdd (wCeSnr q) i) b =
      ((firstRows (wCeW q))ᵀ * firstRows (wCeW q)) a b := by
    simp [Matrix.mul_apply, firstRows_def]
  rw [htop, wCeWr_gram]
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.transpose_apply, Matrix.diagonal_apply, Fin.mk_zero, Fin.mk_one,
      ↓reduceIte, zero_ne_one, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  · change 4 * wCeLam q + ∑ j : Fin (wCeSnr q),
        wCeW q (Fin.natAdd (wCeMpa q + wCeMrr q) j) 0 *
          wCeW q (Fin.natAdd (wCeMpa q + wCeMrr q) j) 0 =
        4 * wCeLam q + (wCeSnr q : ℝ) * wCeH q ^ 2
    have hterm : ∀ j : Fin (wCeSnr q),
        wCeW q (Fin.natAdd (wCeMpa q + wCeMrr q) j) 0 *
          wCeW q (Fin.natAdd (wCeMpa q + wCeMrr q) j) 0 = (wCeH q) ^ 2 := fun j ↦ by
      rw [hbot j 0]; simp only [↓reduceIte]; split_ifs <;> ring
    simp_rw [hterm]; simp
  · rw [zero_add]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hbot j 1]; simp
  · rw [zero_add]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hbot j 1]; simp
  · change wCeLam q + ∑ j : Fin (wCeSnr q),
        wCeW q (Fin.natAdd (wCeMpa q + wCeMrr q) j) 1 *
          wCeW q (Fin.natAdd (wCeMpa q + wCeMrr q) j) 1 = wCeLam q
    have h0 : ∑ j : Fin (wCeSnr q),
        wCeW q (Fin.natAdd (wCeMpa q + wCeMrr q) j) 1 *
          wCeW q (Fin.natAdd (wCeMpa q + wCeMrr q) j) 1 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hbot j 1]; simp
    rw [h0, add_zero]

lemma wCe_eigs (q : ℕ) :
    let hMr := isMappingMatrix_prpsMr (isMap_pairMap (wCeSpr q)) (isMap_pairMap (wCeSrr q))
    lambdaMinWithin Nat.two_pos hMr (firstRows (wCeW q)) = wCeLam q ∧
    lambdaMaxTotal Nat.two_pos (firstRows (wCeW q)) = 4 * wCeLam q ∧
    lambdaMaxTotal Nat.two_pos (wCeW q) = 4 * wCeLam q + (wCeSnr q : ℝ) * (wCeH q) ^ 2 := by
  intro hMr
  have hMr_rep : repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)) * firstRows (wCeW q) =
      firstRows (wCeW q) := by
    rw [repPerp_eq, Matrix.sub_mul, Matrix.one_mul, repProj_eq, Matrix.mul_assoc, Matrix.mul_assoc,
      wCeMr_transpose_mul_Wr, Matrix.mul_zero, Matrix.mul_zero, sub_zero]
  have hgram_eq : (firstRows (wCeW q))ᵀ * repPerp (prpsMr (wCeMpr q) (wCeMrrMat q)) *
      firstRows (wCeW q) = Matrix.diagonal ![4 * wCeLam q, wCeLam q] := by
    rw [Matrix.mul_assoc, hMr_rep, wCeWr_gram]
  change (firstRows (wCeW q))ᵀ * repPerp (prpsMr (pairMap (wCeSpr q)) (pairMap (wCeSrr q))) *
      firstRows (wCeW q) = Matrix.diagonal ![4 * wCeLam q, wCeLam q] at hgram_eq
  have hlam_nn : 0 ≤ wCeLam q := by dsimp [wCeLam]; positivity
  let _ : Nonempty (Fin 2) := ⟨0⟩
  have hmin : lambdaMinWithin Nat.two_pos hMr (firstRows (wCeW q)) = wCeLam q := by
    rw [lambdaMinWithin_eq]
    have h1 := (posSemidef_transpose_mul_mul (repPerp_posSemidef hMr)
      (firstRows (wCeW q))).isHermitian
    refine le_antisymm ?_ (le_minEigenvalue_of_forall_dotProduct h1 fun x ↦ ?_)
    · have hq := h1.minEigenvalue_mul_dotProduct_le ![0, 1]
      have hdot : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ
          ((firstRows (wCeW q))ᵀ * repPerp (prpsMr (pairMap (wCeSpr q)) (pairMap (wCeSrr q))) *
            firstRows (wCeW q)) *ᵥ ![0, 1] = wCeLam q := by
        rw [hgram_eq]; simp [dotProduct, Matrix.mulVec]
      have h11 : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ ![0, 1] = 1 := by simp [dotProduct]
      rw [hdot, h11, mul_one] at hq; exact hq
    · rw [hgram_eq]
      simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [sq_nonneg (x 0), hlam_nn]
  have hdiag_norm : ∀ {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
      (hD : (Matrix.diagonal (![a, b] : Fin 2 → ℝ)).PosSemidef), hD.isHermitian.maxEigenvalue = a :=
    fun {a b} _ hba hD ↦ by
    refine le_antisymm (maxEigenvalue_le_of_forall_dotProduct hD.isHermitian fun x ↦ ?_) ?_
    · simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [sq_nonneg (x 1)]
    · have hq := hD.isHermitian.dotProduct_le_maxEigenvalue_mul ![1, 0]
      simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hq
      linarith
  have hlam_pos : 0 < wCeLam q := by dsimp [wCeLam]; positivity
  have hmax_wr : lambdaMaxTotal Nat.two_pos (firstRows (wCeW q)) = 4 * wCeLam q := by
    have hpd : (Matrix.diagonal (![4 * wCeLam q, wCeLam q] : Fin 2 → ℝ)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i : Fin 2 ↦ by
        fin_cases i <;> simp [hlam_pos.le]
    rw [lambdaMaxTotal_eq_sq_l2_opNorm, ← l2_opNorm_transpose_mul_self, wCeWr_gram,
      Matrix.PosSemidef.l2_opNorm_eq_maxEigenvalue hpd]
    exact hdiag_norm hlam_pos (by linarith) hpd
  have hmax_w : lambdaMaxTotal Nat.two_pos (wCeW q) =
      4 * wCeLam q + (wCeSnr q : ℝ) * (wCeH q) ^ 2 := by
    have hpd : (Matrix.diagonal
        (![4 * wCeLam q + (wCeSnr q : ℝ) * (wCeH q) ^ 2, wCeLam q] : Fin 2 → ℝ)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i : Fin 2 ↦ by
        fin_cases i
        · dsimp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]; positivity
        · dsimp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one]; exact hlam_pos.le
    rw [lambdaMaxTotal_eq_sq_l2_opNorm, ← l2_opNorm_transpose_mul_self, wCeW_gram,
      Matrix.PosSemidef.l2_opNorm_eq_maxEigenvalue hpd]
    exact hdiag_norm hlam_pos (by nlinarith [sq_nonneg (wCeH q),
      (Nat.cast_nonneg (α := ℝ) (wCeSnr q))]) hpd
  exact ⟨hmin, hmax_wr, hmax_w⟩

end WCond1Model

end Papers.arxiv_2310_01918
