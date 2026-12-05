module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. V. Alekseevsky, I. M. Shirokov,
   "Geometry of saccades and saccadic cycles", arXiv:2306.15074 (v1),
   https://arxiv.org/abs/2306.15074. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2306_15074.Saccades

/-!
# Saccadic $n$-Cycles in the Primary and Moving Frames

Formalization of Section 5 (`samplepaper.tex:416-546`) of `arXiv:2306.15074v1`:
- **Saccadic `n`-cycles** (`IsSaccadicCycle`, `IsGazeSaccadicCycle`, and the piecewise geodesic
  rotation curve `saccadicCycleRotCurve` in `SO(3)`).
- **Theorem 1** (`theorem_1_saccadicCycle_primaryFrame`,
  `theorem_1_gazeSaccadicCycle_primaryFrame`, `theorem_1_iff_of_consecutive_axes_linIndep`,
  `theorem_1_necessity_counterexample`):
  existence and uniqueness of a saccadic `n`-cycle (`n ≥ 3`) with prescribed primary-frame axes
  `[Ω₁], ..., [Ω_n]` under `CycleAxesCondition n Ω`, `A₁ = i` when `span(Ω_n, Ω₁) = span(j, k)`,
  full `↔` under distinct consecutive axes `[Ω_{k-1}] ≠ [Ω_k]`, and an explicit 3-cycle
  counterexample showing necessity fails without consecutive axis independence.
- **Lemma 1** (`lemma_1_listingNormal_primary_vs_moving`, `\label{crucial lemma}`):
  `N_A = N_1 i + N_2 j + N_3 k = N_1 i^a - N_2 j^a - N_3 k^a` for `a ∈ S⁺_L`, `A = χ(a)`.
- **Definition 4** (`movingVector`): the moving vector `σ_Ω(a) = Ω^a = Ad_a Ω` and invariance
  of its coordinates in `f^a`.
- **Proposition 4** (`proposition_4_unique_movingFrame_listingPlane`): unique `a = b⁻¹ ∈ S⁺_L`
  such that `Ad_a Π = L_{χ(a)}` for a 2-plane `Π = span(Ω₁, Ω₂)` not containing `i`.
- **Theorem 2** (`theorem_2_saccadicCycle_movingFrame`): existence and uniqueness of a saccadic
  `n`-cycle (`n ≥ 3`) with prescribed moving-frame axes `([Ω₁^{a₁}], ..., [Ω_n^{a_n}])` and
  `a₁ = 1` when `span(Ω_n, Ω₁) = span(j, k)`.
- **Corollary 1** (`corollary_1_movingAxis_coordinates`): primary-frame vs moving-frame
  coordinates `(-ω₁, ω₂, ω₃)` vs `(ω₁, ω₂, ω₃)` of the moving axis vector `Ω_m^{a_m}`.

## Main declarations

- `Papers.«arxiv-2306.15074».IsSaccadicCycle`, `isSaccadicCycle_iff`, `IsGazeSaccadicCycle`,
  `isGazeSaccadicCycle_iff`, `saccadicCycleRotAtStep`, `saccadicCycleRotCurve`,
  `saccadicCycleRotCurve_at_period`, `CycleAxesCondition`, `cycleAxesCondition_iff`.
- `Papers.«arxiv-2306.15074».listingPlane_quatI_eq_span`, `gazeDirection_explicit_formula`,
  `theorem_1_saccadicCycle_primaryFrame`, `theorem_1_gazeSaccadicCycle_primaryFrame`,
  `theorem_1_iff_of_consecutive_axes_linIndep`, `theorem_1_necessity_counterexample`.
- `Papers.«arxiv-2306.15074».lemma_1_listingNormal_primary_vs_moving`.
- `Papers.«arxiv-2306.15074».movingVector`, `movingVector_coords_admissibleFrame`.
- `Papers.«arxiv-2306.15074».linearIndependent_triple_quatI_iff`,
  `proposition_4_unique_movingFrame_listingPlane`.
- `Papers.«arxiv-2306.15074».theorem_2_saccadicCycle_movingFrame`,
  `theorem_2_iff_of_consecutive_axes_linIndep`, `theorem_2_necessity_counterexample`.
- `Papers.«arxiv-2306.15074».corollary_1_movingAxis_coordinates`.
- `Papers.«arxiv-2306.15074».theorem_1_and_2_nondegenerate_witness`.

## Source correspondence

- `samplepaper.tex:416-546` (Section 5, Theorem 1, Lemma 1, Definition 4, Proposition 4,
  Theorem 2, Corollary 1).

## Formalization notes

- In Theorems 1 and 2 (`samplepaper.tex:446-459, 508-516`), sufficiency and uniqueness hold
  unconditionally under conditions (1) and (2), whereas necessity of conditions (1) and (2)
  requires consecutive axes `[Ω_{k-1}] ≠ [Ω_k]` (non-collinear consecutive saccades). Without this
  hypothesis, three distinct points on a single gaze circle (e.g. `a₀ = 1`,
  `a₁ = 4/5 + (3/5) k`, `a₂ = 3/5 + (4/5) k`) form a valid saccadic 3-cycle
  with `Ω₀ = Ω₁ = k`, `Ω₂ = -k`, for which `(Ω₀, Ω₁, i)` is linearly dependent and the cycle
  is non-unique (`theorem_1_necessity_counterexample` and `theorem_2_necessity_counterexample`).
- In the proof of Theorem 2 (`samplepaper.tex:520`), `Π_k` is written `span(Ω_k, Ω_{k+1})`
  instead of `span(Ω_{k-1}, Ω_k)`, and Corollary 1 (`samplepaper.tex:532`) cites "Theorem 4"
  for Theorem 2.
-/

public section

open scoped Quaternion RealInnerProductSpace

namespace Papers.arxiv_2306_15074

/-! ### Saccadic $n$-cycles and piecewise geodesic rotation curves in $SO(3)$ -/

/-- A saccadic `n`-cycle `Sac(a_1, ..., a_{n+1})` (`a_{n+1} = a_1`) in Listing's hemisphere
`S⁺_L` (`samplepaper.tex:416-421`), indexed cyclically by `Fin n`. -/
def IsSaccadicCycle (n : ℕ) [NeZero n] (a : Fin n → ℍ) : Prop :=
  ∀ k : Fin n, a k ∈ listingHemisphere ∧ a k ≠ a (k + 1)

theorem isSaccadicCycle_iff {n : ℕ} [NeZero n] (a : Fin n → ℍ) :
    IsSaccadicCycle n a ↔ ∀ k : Fin n, a k ∈ listingHemisphere ∧ a k ≠ a (k + 1) := by
  unfold IsSaccadicCycle; rfl

/-- A saccadic `n`-cycle `Sac(A_1, ..., A_{n+1})` (`A_{n+1} = A_1`) in the punctured gaze
sphere `S̃²_E` (`samplepaper.tex:420`). -/
def IsGazeSaccadicCycle (n : ℕ) [NeZero n] (A : Fin n → ℍ) : Prop :=
  ∀ k : Fin n, A k ∈ puncturedEyeSphere ∧ A k ≠ A (k + 1)

theorem isGazeSaccadicCycle_iff {n : ℕ} [NeZero n] (A : Fin n → ℍ) :
    IsGazeSaccadicCycle n A ↔ ∀ k : Fin n, A k ∈ puncturedEyeSphere ∧ A k ≠ A (k + 1) := by
  unfold IsGazeSaccadicCycle; rfl

/-- Bijective correspondence between saccadic `n`-cycles in `S⁺_L` and in `S̃²_E`. -/
theorem isSaccadicCycle_iff_isGazeSaccadicCycle {n : ℕ} [NeZero n] (a : Fin n → ℍ) :
    IsSaccadicCycle n a ↔
      (∀ k : Fin n, a k ∈ listingHemisphere) ∧ IsGazeSaccadicCycle n (fun k ↦ hopfMap (a k)) := by
  constructor
  · intro ha
    refine ⟨fun k ↦ (ha k).1, fun k ↦ ⟨hopfMap_mapsTo_puncturedEyeSphere (ha k).1, fun heq ↦ ?_⟩⟩
    dsimp only at heq
    exact (ha k).2 (by rw [← listingSection_hopfMap (ha k).1,
      ← listingSection_hopfMap (ha (k + 1)).1, heq])
  · rintro ⟨ha_hemi, hA⟩ k
    refine ⟨ha_hemi k, fun heq ↦ (hA k).2 ?_⟩
    dsimp only
    rw [heq]

/-- Cumulative rotation in `SO(3)` at switching index `m : ℕ` along a saccadic cycle
(`samplepaper.tex:424-428`). -/
noncomputable def saccadicCycleRotAtStep {n : ℕ} [NeZero n] (A : Fin n → ℍ) :
    ℕ → Matrix.specialOrthogonalGroup (Fin 3) ℝ
  | 0 => 1
  | m + 1 =>
      saccadeRotCurve (A (Fin.ofNat n m)) (A (Fin.ofNat n (m + 1))) 1 *
        saccadicCycleRotAtStep A m

@[simp] theorem saccadicCycleRotAtStep_zero {n : ℕ} [NeZero n] (A : Fin n → ℍ) :
    saccadicCycleRotAtStep A 0 = 1 := by
  rw [saccadicCycleRotAtStep]

@[simp] theorem saccadicCycleRotAtStep_succ {n : ℕ} [NeZero n] (A : Fin n → ℍ) (m : ℕ) :
    saccadicCycleRotAtStep A (m + 1) =
      saccadeRotCurve (A (Fin.ofNat n m)) (A (Fin.ofNat n (m + 1))) 1 *
        saccadicCycleRotAtStep A m := by
  rw [saccadicCycleRotAtStep]

/-- Orbit action `R^{T_m} A_1 = A_{m+1}` at every switching time `T_m` (`samplepaper.tex:427`). -/
theorem saccadicCycleRotAtStep_mulVec {n : ℕ} [NeZero n] {A : Fin n → ℍ}
    (hA : IsGazeSaccadicCycle n A) (m : ℕ) :
    Matrix.mulVec (saccadicCycleRotAtStep A m : Matrix (Fin 3) (Fin 3) ℝ) (pureQuatToVec (A 0)) =
      pureQuatToVec (A (Fin.ofNat n m)) := by
  have hofLp : ∀ x : ℍ, (pureQuatToVec x).ofLp = Quaternion.imVec x :=
    fun x ↦ funext fun i ↦ pureQuatToVec_apply x i
  induction m with
  | zero =>
      simp
  | succ m ih =>
      have h1 : Fin.ofNat n (m + 1) = Fin.ofNat n m + 1 := by
        ext; simp [Fin.val_add, Nat.add_mod]
      rw [saccadicCycleRotAtStep_succ, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ih, h1, hofLp,
        hofLp]
      have hk := hA (Fin.ofNat n m)
      have hk1 := hA (Fin.ofNat n m + 1)
      have hstep := proposition_3_ii_law_of_half_angle hk.1 hk1.1 hk.2 1
      rw [saccadeRotCurve_eq_quatAdSO3 hk.1 hk1.1 hk.2 1,
        quatAdSO3_mulVec _ (mem_eyeSphere_iff.mp (mem_puncturedEyeSphere_iff.mp hk.1).1).1,
        ← hstep.1, hstep.2.2]

/-- Piecewise geodesic rotation curve `R^t` in `SO(3)` along a saccadic `n`-cycle with
switching times `T` (`samplepaper.tex:423-428`). -/
noncomputable def saccadicCycleRotCurve {n : ℕ} [NeZero n] (A : Fin n → ℍ) (T : ℕ → ℝ)
    (t : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  @dite _ (∃ k : ℕ, t < T (k + 1)) (Classical.propDecidable _)
    (fun h ↦
      let j := @Nat.find (fun k ↦ t < T (k + 1)) (Classical.decPred _) h
      saccadeRotCurve (A (Fin.ofNat n j)) (A (Fin.ofNat n (j + 1)))
        ((t - T j) / (T (j + 1) - T j)) * saccadicCycleRotAtStep A j)
    (fun _ ↦ 1)

private lemma saccadicCycleRotCurve_eq_of_mem_Ico {n : ℕ} [NeZero n] (A : Fin n → ℍ)
    {T : ℕ → ℝ} (hT : StrictMono T) {j : ℕ} {t : ℝ} (hlo : T j ≤ t) (hhi : t < T (j + 1)) :
    saccadicCycleRotCurve A T t =
      saccadeRotCurve (A (Fin.ofNat n j)) (A (Fin.ofNat n (j + 1)))
        ((t - T j) / (T (j + 1) - T j)) * saccadicCycleRotAtStep A j := by
  have hex : ∃ k : ℕ, t < T (k + 1) := ⟨j, hhi⟩
  have hfind : @Nat.find (fun k ↦ t < T (k + 1)) (Classical.decPred _) hex = j := by
    apply le_antisymm
      (@Nat.find_le (fun k ↦ t < T (k + 1)) (Classical.decPred _) hex (n := j) hhi)
    by_contra! hlt
    have hle : T (@Nat.find (fun k ↦ t < T (k + 1)) (Classical.decPred _) hex + 1) ≤ T j :=
      hT.monotone hlt
    exact absurd (@Nat.find_spec (fun k ↦ t < T (k + 1)) (Classical.decPred _) hex)
      (not_lt.mpr (hle.trans hlo))
  rw [saccadicCycleRotCurve, dite_eq_left hex]
  dsimp only
  rw [hfind]

private lemma quatAdSO3_one : quatAdSO3 one_mem_unitQuatSphere = 1 := by
  have hmul := quatAdSO3_mul one_mem_unitQuatSphere one_mem_unitQuatSphere
  have heq : quatAdSO3 (unitQuatSphere_mul one_mem_unitQuatSphere one_mem_unitQuatSphere) =
      quatAdSO3 one_mem_unitQuatSphere :=
    (quatAdSO3_eq_iff _ _).mpr (Or.inl (one_mul 1).symm)
  rw [heq] at hmul
  exact (mul_left_cancel (a := quatAdSO3 one_mem_unitQuatSphere)
    (by rw [← hmul, mul_one])).symm

private lemma saccadeRotCurve_zero {A B : ℍ} (hA : A ∈ puncturedEyeSphere)
    (hB : B ∈ puncturedEyeSphere) (hAB : A ≠ B) : saccadeRotCurve A B 0 = 1 := by
  rw [saccadeRotCurve_eq_quatAdSO3 hA hB hAB 0]
  have hexp : NormedSpace.exp
      ((0 * saccadeAngle A B / 2) • saccadeAxis A B) = 1 := by
    rw [zero_mul, zero_div, zero_smul, NormedSpace.exp_zero]
  exact ((quatAdSO3_eq_iff _ one_mem_unitQuatSphere).mpr (Or.inl hexp.symm)).trans quatAdSO3_one

private lemma saccadeRotCurve_eq_rot3D {A B : ℍ} (hA : A ∈ puncturedEyeSphere)
    (hB : B ∈ puncturedEyeSphere) (hAB : A ≠ B) (t : ℝ) :
    saccadeRotCurve A B t =
      rot3D (pureQuatToVec (saccadeAxis A B)) (t * saccadeAngle A B) :=
  (saccadeRotCurve_eq_quatAdSO3 hA hB hAB t).trans
    (quatAdSO3_exp_half (saccadeAxis_mem_eyeSphere hA hB hAB) (t * saccadeAngle A B))

/-- At each switching time `T j`, `saccadicCycleRotCurve A T (T j)` equals
`saccadicCycleRotAtStep A j` (`samplepaper.tex:427`). -/
theorem saccadicCycleRotCurve_at_step {n : ℕ} [NeZero n] {A : Fin n → ℍ}
    (hA : IsGazeSaccadicCycle n A) {T : ℕ → ℝ} (hT : StrictMono T) (j : ℕ) :
    saccadicCycleRotCurve A T (T j) = saccadicCycleRotAtStep A j := by
  have h1 : Fin.ofNat n (j + 1) = Fin.ofNat n j + 1 := by
    ext; simp [Fin.val_add, Nat.add_mod]
  have hk := hA (Fin.ofNat n j)
  have hk1 := hA (Fin.ofNat n j + 1)
  rw [saccadicCycleRotCurve_eq_of_mem_Ico A hT le_rfl (hT (Nat.lt_succ_self j)),
    sub_self, zero_div, h1, saccadeRotCurve_zero hk.1 hk1.1 hk.2, one_mul]

/-- Orbit action `R^{T_j} A_1 = A_{j+1}` of `saccadicCycleRotCurve` at each switching time `T j`
(`samplepaper.tex:427`). -/
theorem saccadicCycleRotCurve_at_step_mulVec {n : ℕ} [NeZero n] {A : Fin n → ℍ}
    (hA : IsGazeSaccadicCycle n A) {T : ℕ → ℝ} (hT : StrictMono T) (j : ℕ) :
    Matrix.mulVec (saccadicCycleRotCurve A T (T j) : Matrix (Fin 3) (Fin 3) ℝ)
      (pureQuatToVec (A 0)) = pureQuatToVec (A (Fin.ofNat n j)) := by
  rw [saccadicCycleRotCurve_at_step hA hT j, saccadicCycleRotAtStep_mulVec hA j]

/-- Closed orbit `R^{T_n} A_1 = A_1` at the full period `T n` of a saccadic `n`-cycle
(`samplepaper.tex:427`). -/
theorem saccadicCycleRotCurve_at_period {n : ℕ} [NeZero n] {A : Fin n → ℍ}
    (hA : IsGazeSaccadicCycle n A) {T : ℕ → ℝ} (hT : StrictMono T) :
    Matrix.mulVec (saccadicCycleRotCurve A T (T n) : Matrix (Fin 3) (Fin 3) ℝ)
      (pureQuatToVec (A 0)) = pureQuatToVec (A 0) := by
  have hn0 : Fin.ofNat n n = 0 := by ext; simp
  rw [saccadicCycleRotCurve_at_step_mulVec hA hT n, hn0]

/-- On each time interval `[T j, T (j + 1)]`, `saccadicCycleRotCurve A T (T j + s)` rotates
`A_{j+1}` around `[Ω_{j+1}]` by angle `(s / (T (j + 1) - T j)) * φ_{j+1}`
(`samplepaper.tex:427`). -/
theorem saccadicCycleRotCurve_segment_mulVec {n : ℕ} [NeZero n] {A : Fin n → ℍ}
    (hA : IsGazeSaccadicCycle n A) {T : ℕ → ℝ} (hT : StrictMono T)
    (j : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ T (j + 1) - T j) :
    Matrix.mulVec (saccadicCycleRotCurve A T (T j + s) : Matrix (Fin 3) (Fin 3) ℝ)
      (pureQuatToVec (A 0)) =
      Matrix.mulVec
        (rot3D
          (pureQuatToVec (saccadeAxis (A (Fin.ofNat n j)) (A (Fin.ofNat n (j + 1)))))
          ((s / (T (j + 1) - T j)) *
            saccadeAngle (A (Fin.ofNat n j)) (A (Fin.ofNat n (j + 1)))) :
          Matrix (Fin 3) (Fin 3) ℝ)
        (pureQuatToVec (A (Fin.ofNat n j))) := by
  have h1 : Fin.ofNat n (j + 1) = Fin.ofNat n j + 1 := by
    ext; simp [Fin.val_add, Nat.add_mod]
  have hk := hA (Fin.ofNat n j)
  have hk1 := hA (Fin.ofNat n j + 1)
  by_cases hlt : s < T (j + 1) - T j
  · have hlo : T j ≤ T j + s := le_add_of_nonneg_right hs0
    have hhi : T j + s < T (j + 1) := by linarith
    rw [saccadicCycleRotCurve_eq_of_mem_Ico A hT hlo hhi, add_sub_cancel_left,
      Submonoid.coe_mul, ← Matrix.mulVec_mulVec, saccadicCycleRotAtStep_mulVec hA j,
      h1, saccadeRotCurve_eq_rot3D hk.1 hk1.1 hk.2]
  · have heq : s = T (j + 1) - T j := le_antisymm hs1 (not_lt.mp hlt)
    have hden : T (j + 1) - T j ≠ 0 := sub_ne_zero.mpr (hT (Nat.lt_succ_self j)).ne'
    have hts : T j + s = T (j + 1) := by rw [heq, add_sub_cancel]
    have hdiv : s / (T (j + 1) - T j) = 1 := by rw [heq, div_self hden]
    rw [hts, saccadicCycleRotCurve_at_step hA hT (j + 1),
      saccadicCycleRotAtStep_mulVec hA (j + 1), hdiv, h1,
      ← saccadeRotCurve_eq_rot3D hk.1 hk1.1 hk.2 1]
    have hofLp : ∀ x : ℍ, (pureQuatToVec x).ofLp = Quaternion.imVec x :=
      fun x ↦ funext fun i ↦ pureQuatToVec_apply x i
    rw [hofLp, hofLp]
    have hstep := proposition_3_ii_law_of_half_angle hk.1 hk1.1 hk.2 1
    rw [saccadeRotCurve_eq_quatAdSO3 hk.1 hk1.1 hk.2 1,
      quatAdSO3_mulVec _ (mem_eyeSphere_iff.mp (mem_puncturedEyeSphere_iff.mp hk.1).1).1,
      ← hstep.1, hstep.2.2]

/-! ### Plane-from-axes construction and Theorem 1 -/

/-- Conditions (1) and (2) of **Theorem 1** (`samplepaper.tex:452-456`) on a cyclic system
`Ω : Fin n → ℍ` of `n ≥ 3` unit vectors in `E³`. -/
def CycleAxesCondition (n : ℕ) [NeZero n] (Ω : Fin n → ℍ) : Prop :=
  (∀ k : Fin n, LinearIndependent ℝ ![Ω k, Ω (k + 1), quatI]) ∧
  (∀ k : Fin n, LinearIndependent ℝ ![Ω k, Ω (k + 1), Ω (k + 2)])

theorem cycleAxesCondition_iff {n : ℕ} [NeZero n] (Ω : Fin n → ℍ) :
    CycleAxesCondition n Ω ↔
      (∀ k : Fin n, LinearIndependent ℝ ![Ω k, Ω (k + 1), quatI]) ∧
      (∀ k : Fin n, LinearIndependent ℝ ![Ω k, Ω (k + 1), Ω (k + 2)]) := by
  unfold CycleAxesCondition; rfl

/-- The primary Listing plane `L_i = i⊥` coincides with `span(j, k)` (`samplepaper.tex:492`). -/
theorem listingPlane_quatI_eq_span :
    listingPlane quatI = Submodule.span ℝ ({quatJ, quatK} : Set ℍ) := by
  apply le_antisymm
  · intro v hv
    rcases mem_listingPlane_iff.mp hv with ⟨hv_re, hv_i⟩
    rw [listingNormal_quatI, Quaternion.inner_def] at hv_i
    simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, quatI_re, quatI_imI, quatI_imJ, quatI_imK] at hv_i
    have himI0 : v.imI = 0 := by linarith
    rw [Submodule.mem_span_pair]
    refine ⟨v.imJ, v.imK, ?_⟩
    ext <;> simp [hv_re, himI0]
  · intro v hv
    rw [Submodule.mem_span_pair] at hv
    rcases hv with ⟨c₁, c₂, rfl⟩
    exact Submodule.add_mem _
      (Submodule.smul_mem _ c₁ (mem_listingPlane_iff.mpr ⟨by simp, by simp [Quaternion.inner_def]⟩))
      (Submodule.smul_mem _ c₂ (mem_listingPlane_iff.mpr ⟨by simp, by simp [Quaternion.inner_def]⟩))

private lemma span_saccadeAxis_eq_span_of_mem_listingPlane {A B v : ℍ}
    (hA : A ∈ puncturedEyeSphere) (hB : B ∈ puncturedEyeSphere) (hAB : A ≠ B)
    (hv : v ∈ eyeSphere) (hvA : v ∈ listingPlane A) (hvB : v ∈ listingPlane B) :
    Submodule.span ℝ {saccadeAxis A B} = Submodule.span ℝ {v} := by
  have hinter : v ∈ listingPlane A ⊓ listingPlane B := Submodule.mem_inf.mpr ⟨hvA, hvB⟩
  rw [mem_listingPlane_inter_iff_mem_span_saccadeAxis hA hB hAB,
    Submodule.mem_span_singleton] at hinter
  rcases hinter with ⟨c, hc⟩
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hc
    have := (mem_eyeSphere_iff.mp hv).2
    simp [← hc] at this
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    exact ⟨c⁻¹, by rw [← hc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]⟩
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    exact ⟨c, hc⟩

private lemma mem_listingPlane_left_of_span_saccadeAxis_eq {A B v : ℍ}
    (h : Submodule.span ℝ {saccadeAxis A B} = Submodule.span ℝ {v}) :
    v ∈ listingPlane A := by
  have hmem : v ∈ Submodule.span ℝ {v} := Submodule.subset_span rfl
  rw [← h, Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨c, hc⟩
  rw [← hc]
  exact Submodule.smul_mem _ c (saccadeAxis_mem_listingPlane_left A B)

private lemma mem_listingPlane_right_of_span_saccadeAxis_eq {A B v : ℍ}
    (h : Submodule.span ℝ {saccadeAxis A B} = Submodule.span ℝ {v}) :
    v ∈ listingPlane B := by
  have hmem : v ∈ Submodule.span ℝ {v} := Submodule.subset_span rfl
  rw [← h, Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨c, hc⟩
  rw [← hc]
  exact Submodule.smul_mem _ c (saccadeAxis_mem_listingPlane_right A B)

private lemma linearIndependent_pair_of_triple {u v w : ℍ}
    (hli : LinearIndependent ℝ ![u, v, w]) : LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have h3 := hli ![g 0, g 1, 0] (by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Function.comp_apply,
      Fin.succ_zero_eq_one, Matrix.vecHead, Matrix.vecTail, zero_smul, add_zero]
    exact hg)
  intro i
  fin_cases i
  · exact h3 0
  · exact h3 1

private lemma inner_quatI_quatCross_ne_zero_of_linearIndependent {u v : ℍ}
    (hu : u ∈ eyeSphere) (hv : v ∈ eyeSphere) (hli : LinearIndependent ℝ ![u, v, quatI]) :
    ⟪quatI, quatCross u v⟫ ≠ 0 := by
  intro h0
  have hli2 : LinearIndependent ℝ ![u, v] := linearIndependent_pair_of_triple hli
  have hu_re := (mem_eyeSphere_iff.mp hu).1
  have hv_re := (mem_eyeSphere_iff.mp hv).1
  have hcross_ne : quatCross u v ≠ 0 :=
    mt (quatCross_eq_zero_iff_not_linearIndependent hu_re hv_re).mp (not_not.mpr hli2)
  let c₀ : ℝ := ⟪quatCross u v, quatCross v quatI⟫
  let c₁ : ℝ := ⟪quatCross u v, quatCross quatI u⟫
  let c₂ : ℝ := ⟪quatCross u v, quatCross u v⟫
  have hsum_zero : c₀ • u + c₁ • v + c₂ • quatI = 0 := by
    ext
    · simp [c₀, c₁, c₂, hu_re, hv_re]
    · simp only [c₀, c₁, c₂, quatCross_re, quatCross_imI, quatCross_imJ, quatCross_imK,
        Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
        Quaternion.imJ_star, Quaternion.imK_star, Quaternion.imI_add, Quaternion.imI_smul,
        Quaternion.imI_zero, quatI_re, quatI_imI, quatI_imJ, quatI_imK, smul_eq_mul] at h0 ⊢
      linear_combination
        (u.imJ * v.imK - u.imK * v.imJ) * h0
    · simp only [c₀, c₁, c₂, quatCross_re, quatCross_imI, quatCross_imJ, quatCross_imK,
        Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
        Quaternion.imJ_star, Quaternion.imK_star, Quaternion.imJ_add, Quaternion.imJ_smul,
        Quaternion.imJ_zero, quatI_re, quatI_imI, quatI_imJ, quatI_imK, smul_eq_mul] at h0 ⊢
      linear_combination
        (u.imK * v.imI - u.imI * v.imK) * h0
    · simp only [c₀, c₁, c₂, quatCross_re, quatCross_imI, quatCross_imJ, quatCross_imK,
        Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
        Quaternion.imJ_star, Quaternion.imK_star, Quaternion.imK_add, Quaternion.imK_smul,
        Quaternion.imK_zero, quatI_re, quatI_imI, quatI_imJ, quatI_imK, smul_eq_mul] at h0 ⊢
      linear_combination
        (u.imI * v.imJ - u.imJ * v.imI) * h0
  have hcoeff := Fintype.linearIndependent_iff.mp hli ![c₀, c₁, c₂] (by
    rw [Fin.sum_univ_three]; exact hsum_zero)
  have hc₂ : c₂ = 0 := hcoeff 2
  have hc₂_eq : c₂ = (quatCross u v).normSq := by
    simp only [c₂, quatCross_re, quatCross_imI, quatCross_imJ, quatCross_imK,
      Quaternion.normSq_def', Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    ring
  rw [hc₂_eq, Quaternion.normSq_eq_zero] at hc₂
  exact hcross_ne hc₂

private lemma hopfMap_neg_mul_quatI {N : ℍ} (hN : N ∈ eyeSphere) :
    hopfMap (-N * quatI) = (2 * ⟪N, quatI⟫) • N - quatI := by
  rcases mem_eyeSphere_iff.mp hN with ⟨hre, hnsq⟩
  simp only [Quaternion.normSq_def', hre, zero_pow (by decide : 2 ≠ 0), zero_add] at hnsq
  rw [hopfMap_coords]
  ext
  · simp [hre]
  · simp [Quaternion.inner_def, hre]; linarith
  · simp [Quaternion.inner_def, hre]; ring
  · simp [Quaternion.inner_def, hre]; ring

private noncomputable def listingPlaneSpanNormal (u v : ℍ) : ℍ :=
  let c := quatCross u v
  let sgn : ℝ := if 0 < ⟪quatI, c⟫ then 1 else -1
  (sgn * ‖c‖⁻¹) • c

private lemma listingPlaneSpanNormal_spec {u v : ℍ} (hu : u ∈ eyeSphere) (hv : v ∈ eyeSphere)
    (hli : LinearIndependent ℝ ![u, v, quatI]) :
    let N := listingPlaneSpanNormal u v
    N ∈ eyeSphere ∧ 0 < ⟪N, quatI⟫ ∧
      -N * quatI ∈ listingHemisphere ∧
      listingPlane (hopfMap (-N * quatI)) = Submodule.span ℝ ({u, v} : Set ℍ) := by
  have hli2 : LinearIndependent ℝ ![u, v] := linearIndependent_pair_of_triple hli
  have hinner_ne := inner_quatI_quatCross_ne_zero_of_linearIndependent hu hv hli
  set c := quatCross u v
  have hc_re : c.re = 0 := quatCross_re u v
  have hc_ne : c ≠ 0 := fun h0 ↦ hinner_ne (by simp [c, h0])
  have hc_norm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  set sgn : ℝ := if 0 < ⟪quatI, c⟫ then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hN_eq : listingPlaneSpanNormal u v = (sgn * ‖c‖⁻¹) • c := rfl
  set N := listingPlaneSpanNormal u v
  have hN_eye : N ∈ eyeSphere := by
    refine mem_eyeSphere_iff.mpr ⟨by simp [hN_eq, hc_re], ?_⟩
    rw [hN_eq, Quaternion.normSq_smul, mul_pow, hsgn_sq, one_mul, inv_pow,
      Quaternion.normSq_eq_norm_mul_self, ← sq, inv_mul_cancel₀ (pow_ne_zero 2 hc_norm_pos.ne')]
  have hN_i : 0 < ⟪N, quatI⟫ := by
    rw [hN_eq, real_inner_smul_left, real_inner_comm]
    dsimp [sgn]
    split_ifs with hpos
    · rw [one_mul]; exact mul_pos (inv_pos.mpr hc_norm_pos) hpos
    · have hneg : ⟪quatI, c⟫ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hinner_ne
      have : -1 * ‖c‖⁻¹ * ⟪quatI, c⟫ = ‖c‖⁻¹ * (-⟪quatI, c⟫) := by ring
      rw [this]
      exact mul_pos (inv_pos.mpr hc_norm_pos) (neg_pos.mpr hneg)
  have ha_hemi : -N * quatI ∈ listingHemisphere := neg_mul_quatI_mem_listingHemisphere hN_eye hN_i
  have hNA : listingNormal (hopfMap (-N * quatI)) = N :=
    listingNormal_hopfMap_neg_mul_quatI hN_eye hN_i
  have hu_L : u ∈ listingPlane (hopfMap (-N * quatI)) := by
    refine mem_listingPlane_iff.mpr ⟨(mem_eyeSphere_iff.mp hu).1, ?_⟩
    rw [hNA, hN_eq, real_inner_smul_right, real_inner_comm, inner_quatCross_left, mul_zero]
  have hv_L : v ∈ listingPlane (hopfMap (-N * quatI)) := by
    refine mem_listingPlane_iff.mpr ⟨(mem_eyeSphere_iff.mp hv).1, ?_⟩
    rw [hNA, hN_eq, real_inner_smul_right, real_inner_comm, inner_quatCross_right, mul_zero]
  exact ⟨hN_eye, hN_i, ha_hemi, proposition_3_iii_listingPlane_eq_span
    (hopfMap_mapsTo_puncturedEyeSphere ha_hemi) hu hv hu_L hv_L hli2⟩

/-- Given two unit vectors `u, v ∈ S²_E` such that `(u, v, i)` is linearly independent,
there exists a unique gaze direction `A ∈ S̃²_E` whose Listing plane `L_A` is `span(u, v)`
(equivalently, a unique `a ∈ S⁺_L` with `L_{χ(a)} = span(u, v)`). -/
theorem existsUnique_listingPlane_eq_span {u v : ℍ} (hu : u ∈ eyeSphere) (hv : v ∈ eyeSphere)
    (hli : LinearIndependent ℝ ![u, v, quatI]) :
    ∃! a : ℍ, a ∈ listingHemisphere ∧
      listingPlane (hopfMap a) = Submodule.span ℝ ({u, v} : Set ℍ) := by
  obtain ⟨_, _, ha_hemi, hplane⟩ := listingPlaneSpanNormal_spec hu hv hli
  let a : ℍ := -(listingPlaneSpanNormal u v) * quatI
  refine ⟨a, ⟨ha_hemi, hplane⟩, ?_⟩
  rintro a' ⟨ha'_hemi, hplane'⟩
  have hA' := hopfMap_mapsTo_puncturedEyeSphere ha'_hemi
  have hA := hopfMap_mapsTo_puncturedEyeSphere ha_hemi
  have hhopf_eq : hopfMap a' = hopfMap a :=
    (listingPlane_eq_iff hA' hA).mp (hplane'.trans hplane.symm)
  rw [← listingSection_hopfMap ha'_hemi, hhopf_eq, listingSection_hopfMap ha_hemi]

/-- **Explicit formula for gaze directions in Theorem 1** (`samplepaper.tex:445`):
If `a ∈ S⁺_L` satisfies `L_{χ(a)} = span(Ω₁, Ω₂)` for `Ω₁, Ω₂ ∈ S²_E` with `(Ω₁, Ω₂, i)` linearly
independent, then `χ(a) = (2 ⟪Ω₁ × Ω₂, i⟫ / ‖Ω₁ × Ω₂‖²) (Ω₁ × Ω₂) - i`. -/
theorem gazeDirection_explicit_formula {Ω₁ Ω₂ a : ℍ}
    (hΩ₁ : Ω₁ ∈ eyeSphere) (hΩ₂ : Ω₂ ∈ eyeSphere)
    (hli : LinearIndependent ℝ ![Ω₁, Ω₂, quatI])
    (ha : a ∈ listingHemisphere)
    (hplane : listingPlane (hopfMap a) = Submodule.span ℝ ({Ω₁, Ω₂} : Set ℍ)) :
    hopfMap a =
      ((2 * ⟪quatCross Ω₁ Ω₂, quatI⟫) / (quatCross Ω₁ Ω₂).normSq) • quatCross Ω₁ Ω₂ - quatI := by
  obtain ⟨hN_eye, _, ha0_hemi, hplane0⟩ := listingPlaneSpanNormal_spec hΩ₁ hΩ₂ hli
  obtain ⟨_, _, huniq⟩ := existsUnique_listingPlane_eq_span hΩ₁ hΩ₂ hli
  have ha_eq : a = -(listingPlaneSpanNormal Ω₁ Ω₂) * quatI :=
    (huniq a ⟨ha, hplane⟩).trans (huniq _ ⟨ha0_hemi, hplane0⟩).symm
  rw [ha_eq, hopfMap_neg_mul_quatI hN_eye]
  set c := quatCross Ω₁ Ω₂
  set sgn : ℝ := if 0 < ⟪quatI, c⟫ then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hN_eq : listingPlaneSpanNormal Ω₁ Ω₂ = (sgn * ‖c‖⁻¹) • c := rfl
  rw [hN_eq, real_inner_smul_left, smul_smul]
  congr 1
  have hcoeff : 2 * (sgn * ‖c‖⁻¹ * ⟪c, quatI⟫) * (sgn * ‖c‖⁻¹) =
      (2 * ⟪c, quatI⟫) / c.normSq := by
    have hnsq : c.normSq = ‖c‖ ^ 2 := by
      rw [Quaternion.normSq_eq_norm_mul_self, sq]
    rw [hnsq, div_eq_mul_inv, ← inv_pow]
    calc 2 * (sgn * ‖c‖⁻¹ * ⟪c, quatI⟫) * (sgn * ‖c‖⁻¹)
        = (2 * ⟪c, quatI⟫) * (sgn ^ 2 * (‖c‖⁻¹) ^ 2) := by ring
      _ = (2 * ⟪c, quatI⟫) * (‖c‖⁻¹) ^ 2 := by rw [hsgn_sq, one_mul]
  rw [hcoeff]

/-- **Theorem 1 (existence, uniqueness, and primary-frame specialization)**
(`samplepaper.tex:446-459`):
Let `(Ω_1, ..., Ω_n)` be a system of `n ≥ 3` unit vectors in `E³` satisfying
`CycleAxesCondition n Ω`. Then there exists a unique saccadic `n`-cycle
`Sac(a_1, ..., a_{n+1})` (`a_{n+1} = a_1`, `a_k ∈ S⁺_L`, `A_k = χ(a_k)`) with rotation axes
`[Ω_1], ..., [Ω_n]`. Moreover, if `span(Ω_n, Ω_1) = span(j, k)` then `A_1 = A_{n+1} = i`. -/
theorem theorem_1_saccadicCycle_primaryFrame {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {Ω : Fin n → ℍ} (hΩ : ∀ k : Fin n, Ω k ∈ eyeSphere)
    (hcond : CycleAxesCondition n Ω) :
    ∃ (a : Fin n → ℍ),
      IsSaccadicCycle n a ∧
      (∀ k : Fin n,
        Submodule.span ℝ {saccadeAxis (hopfMap (a k)) (hopfMap (a (k + 1)))} =
          Submodule.span ℝ {Ω k}) ∧
      (∀ a' : Fin n → ℍ,
        IsSaccadicCycle n a' →
        (∀ k : Fin n,
          Submodule.span ℝ {saccadeAxis (hopfMap (a' k)) (hopfMap (a' (k + 1)))} =
            Submodule.span ℝ {Ω k}) →
        a' = a) ∧
      (Submodule.span ℝ ({Ω ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩, Ω 0} : Set ℍ) =
          Submodule.span ℝ ({quatJ, quatK} : Set ℍ) →
        hopfMap (a 0) = quatI) := by
  have h_ex : ∀ k : Fin n, ∃! ak : ℍ, ak ∈ listingHemisphere ∧
      listingPlane (hopfMap ak) = Submodule.span ℝ ({Ω (k - 1), Ω k} : Set ℍ) := by
    intro k
    have hk1 : (k - 1) + 1 = k := sub_add_cancel k 1
    have hli := hcond.1 (k - 1)
    rw [hk1] at hli
    exact existsUnique_listingPlane_eq_span (hΩ (k - 1)) (hΩ k) hli
  choose a ha_spec ha_uniq using h_ex
  have ha_hemi : ∀ k : Fin n, a k ∈ listingHemisphere := fun k ↦ (ha_spec k).1
  have ha_plane : ∀ k : Fin n,
      listingPlane (hopfMap (a k)) = Submodule.span ℝ ({Ω (k - 1), Ω k} : Set ℍ) :=
    fun k ↦ (ha_spec k).2
  have ha_ne : ∀ k : Fin n, a k ≠ a (k + 1) := by
    intro k heq
    have h1 : Ω (k + 1) ∈ listingPlane (hopfMap (a (k + 1))) := by
      rw [ha_plane (k + 1)]
      exact Submodule.subset_span (by simp)
    rw [← heq, ha_plane k] at h1
    rw [Submodule.mem_span_pair] at h1
    rcases h1 with ⟨c₁, c₂, hc⟩
    have hli2 := hcond.2 (k - 1)
    have hk1 : (k - 1) + 1 = k := sub_add_cancel k 1
    have hk2 : (k - 1) + 2 = k + 1 := by
      have h2 : (2 : Fin n) = 1 + 1 := by ext; simp [Fin.val_add]
      rw [h2, ← add_assoc, hk1]
    rw [hk1, hk2] at hli2
    have hdep := Fintype.linearIndependent_iff.mp hli2 ![c₁, c₂, -1] (by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Function.comp_apply, Fin.succ_zero_eq_one, Matrix.vecHead, Matrix.vecTail]
      rw [hc, neg_smul, one_smul, add_neg_cancel])
    have h2 := hdep 2
    simp at h2
  have hcycle : IsSaccadicCycle n a := fun k ↦ ⟨ha_hemi k, ha_ne k⟩
  have haxes : ∀ k : Fin n,
      Submodule.span ℝ {saccadeAxis (hopfMap (a k)) (hopfMap (a (k + 1)))} =
        Submodule.span ℝ {Ω k} := by
    intro k
    have hAk := hopfMap_mapsTo_puncturedEyeSphere (ha_hemi k)
    have hAk1 := hopfMap_mapsTo_puncturedEyeSphere (ha_hemi (k + 1))
    have hAk_ne : hopfMap (a k) ≠ hopfMap (a (k + 1)) := fun heq ↦
      ha_ne k (by rw [← listingSection_hopfMap (ha_hemi k),
        ← listingSection_hopfMap (ha_hemi (k + 1)), heq])
    refine span_saccadeAxis_eq_span_of_mem_listingPlane hAk hAk1 hAk_ne (hΩ k) ?_ ?_
    · rw [ha_plane k]; exact Submodule.subset_span (by simp)
    · rw [ha_plane (k + 1), add_sub_cancel_right]; exact Submodule.subset_span (by simp)
  refine ⟨a, hcycle, haxes, ?_, ?_⟩
  · intro a' hcycle' haxes'
    funext k
    refine ha_uniq k (a' k) ⟨(hcycle' k).1, ?_⟩
    have hAk' := hopfMap_mapsTo_puncturedEyeSphere (hcycle' k).1
    have hΩk1_mem : Ω (k - 1) ∈ listingPlane (hopfMap (a' k)) := by
      have h := mem_listingPlane_right_of_span_saccadeAxis_eq (haxes' (k - 1))
      rwa [sub_add_cancel] at h
    have hΩk_mem : Ω k ∈ listingPlane (hopfMap (a' k)) :=
      mem_listingPlane_left_of_span_saccadeAxis_eq (haxes' k)
    have hli2 : LinearIndependent ℝ ![Ω (k - 1), Ω k] := by
      have h := linearIndependent_pair_of_triple (hcond.1 (k - 1))
      rwa [sub_add_cancel] at h
    exact proposition_3_iii_listingPlane_eq_span hAk' (hΩ (k - 1)) (hΩ k) hΩk1_mem hΩk_mem hli2
  · intro hspan0
    have h0_sub : (0 : Fin n) - 1 = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
      ext
      simp only [Fin.val_sub, Fin.val_zero, Fin.val_one']
      rcases n with _ | _ | _ | m
      · exact absurd (NeZero.ne 0) (by simp)
      · omega
      · omega
      · simp
    have hL0 : listingPlane (hopfMap (a 0)) = listingPlane quatI := by
      rw [ha_plane 0, h0_sub, hspan0, listingPlane_quatI_eq_span]
    exact (listingPlane_eq_iff (hopfMap_mapsTo_puncturedEyeSphere (ha_hemi 0))
      quatI_mem_puncturedEyeSphere).mp hL0

/-- **Theorem 1 (direct gaze-sphere formulation)** (`samplepaper.tex:446-459`):
Let `(Ω_1, ..., Ω_n)` be a system of `n ≥ 3` unit vectors in `E³` satisfying
`CycleAxesCondition n Ω`. Then there exists a unique saccadic `n`-cycle
`Sac(A_1, ..., A_{n+1})` (`A_{n+1} = A_1`, `A_k ∈ S̃²_E`) in the punctured gaze sphere with
rotation axes `[Ω_1], ..., [Ω_n]`. Moreover, if `span(Ω_n, Ω_1) = span(j, k)` then
`A_1 = A_{n+1} = i`. -/
theorem theorem_1_gazeSaccadicCycle_primaryFrame {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {Ω : Fin n → ℍ} (hΩ : ∀ k : Fin n, Ω k ∈ eyeSphere)
    (hcond : CycleAxesCondition n Ω) :
    ∃ (A : Fin n → ℍ),
      IsGazeSaccadicCycle n A ∧
      (∀ k : Fin n,
        Submodule.span ℝ {saccadeAxis (A k) (A (k + 1))} =
          Submodule.span ℝ {Ω k}) ∧
      (∀ A' : Fin n → ℍ,
        IsGazeSaccadicCycle n A' →
        (∀ k : Fin n,
          Submodule.span ℝ {saccadeAxis (A' k) (A' (k + 1))} =
            Submodule.span ℝ {Ω k}) →
        A' = A) ∧
      (Submodule.span ℝ ({Ω ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩, Ω 0} : Set ℍ) =
          Submodule.span ℝ ({quatJ, quatK} : Set ℍ) →
        A 0 = quatI) := by
  obtain ⟨a, ha_cycle, ha_axes, ha_uniq, ha_spec⟩ :=
    theorem_1_saccadicCycle_primaryFrame hn hΩ hcond
  refine ⟨fun k ↦ hopfMap (a k),
    (isSaccadicCycle_iff_isGazeSaccadicCycle a).mp ha_cycle |>.2, ha_axes, ?_, ha_spec⟩
  intro A' hA'_cycle hA'_axes
  let a' : Fin n → ℍ := fun k ↦ listingSection (A' k)
  have ha'_hemi : ∀ k : Fin n, a' k ∈ listingHemisphere :=
    fun k ↦ listingSection_mapsTo_listingHemisphere (hA'_cycle k).1
  have ha'_hopf : ∀ k : Fin n, hopfMap (a' k) = A' k :=
    fun k ↦ hopfMap_listingSection (hA'_cycle k).1
  have ha'_cycle : IsSaccadicCycle n a' := by
    rw [isSaccadicCycle_iff_isGazeSaccadicCycle]
    refine ⟨ha'_hemi, fun k ↦ ?_⟩
    dsimp only
    rw [ha'_hopf k, ha'_hopf (k + 1)]
    exact hA'_cycle k
  have ha'_axes : ∀ k : Fin n,
      Submodule.span ℝ {saccadeAxis (hopfMap (a' k)) (hopfMap (a' (k + 1)))} =
        Submodule.span ℝ {Ω k} := by
    intro k
    rw [ha'_hopf k, ha'_hopf (k + 1)]
    exact hA'_axes k
  have ha'_eq : a' = a := ha_uniq a' ha'_cycle ha'_axes
  funext k
  rw [← ha'_hopf k, ha'_eq]

private lemma linearIndependent_triple_of_listingPlane_span
    {u v w A₁ A₂ : ℍ} (hA₁ : A₁ ∈ puncturedEyeSphere) (hA₂ : A₂ ∈ puncturedEyeSphere)
    (hA₁₂ : A₁ ≠ A₂) (hv : v ∈ eyeSphere) (hw : w ∈ eyeSphere)
    (hpl₁ : listingPlane A₁ = Submodule.span ℝ ({u, v} : Set ℍ))
    (hpl₂ : listingPlane A₂ = Submodule.span ℝ ({v, w} : Set ℍ))
    (huv : LinearIndependent ℝ ![u, v]) (hvw : LinearIndependent ℝ ![v, w]) :
    LinearIndependent ℝ ![u, v, w] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Function.comp_apply,
    Fin.succ_zero_eq_one, Matrix.vecHead, Matrix.vecTail] at hg
  have hg2 : g 2 = 0 := by
    by_contra hg2_ne
    have hw_mem : w ∈ listingPlane A₁ := by
      have heq2 : w = (-(g 0 / g 2)) • u + (-(g 1 / g 2)) • v := by
        have h1 : g 2 • w = (-g 0) • u + (-g 1) • v := by
          rw [neg_smul, neg_smul, ← neg_add]
          exact eq_neg_of_add_eq_zero_right hg
        calc w = (g 2)⁻¹ • (g 2 • w) := by
              rw [smul_smul, inv_mul_cancel₀ hg2_ne, one_smul]
          _ = (g 2)⁻¹ • ((-g 0) • u + (-g 1) • v) := by rw [h1]
          _ = (-(g 0 / g 2)) • u + (-(g 1 / g 2)) • v := by
              rw [smul_add, smul_smul, smul_smul]; congr 1 <;> congr 1 <;> ring
      rw [heq2, hpl₁, Submodule.mem_span_pair]
      exact ⟨-(g 0 / g 2), -(g 1 / g 2), rfl⟩
    have hv_mem : v ∈ listingPlane A₁ := by
      rw [hpl₁]; exact Submodule.subset_span (by simp)
    have h1 : listingPlane A₁ = Submodule.span ℝ ({v, w} : Set ℍ) :=
      proposition_3_iii_listingPlane_eq_span hA₁ hv hw hv_mem hw_mem hvw
    exact hA₁₂ ((listingPlane_eq_iff hA₁ hA₂).mp (h1.trans hpl₂.symm))
  have hg' : g 0 • u + g 1 • v = 0 := by
    calc g 0 • u + g 1 • v
        = g 0 • u + g 1 • v + g 2 • w := by rw [hg2, zero_smul, add_zero]
      _ = 0 := hg
  have h12 := Fintype.linearIndependent_iff.mp huv ![g 0, g 1] (by
    rw [Fin.sum_univ_two]; exact hg')
  intro i; fin_cases i
  · exact h12 0
  · exact h12 1
  · exact hg2

/-- **Theorem 1 (full `↔` under distinct consecutive axes)** (`samplepaper.tex:446-456`):
When consecutive axes `[Ω_{k-1}] ≠ [Ω_k]` are distinct (linearly independent), a saccadic
`n`-cycle (`n ≥ 3`) with axes `[Ω_k]` exists if and only if `CycleAxesCondition n Ω`. -/
theorem theorem_1_iff_of_consecutive_axes_linIndep {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {Ω : Fin n → ℍ} (hΩ : ∀ k : Fin n, Ω k ∈ eyeSphere)
    (hconsec : ∀ k : Fin n, LinearIndependent ℝ ![Ω k, Ω (k + 1)]) :
    (∃ a : Fin n → ℍ, IsSaccadicCycle n a ∧
      ∀ k : Fin n,
        Submodule.span ℝ {saccadeAxis (hopfMap (a k)) (hopfMap (a (k + 1)))} =
          Submodule.span ℝ {Ω k}) ↔
      CycleAxesCondition n Ω := by
  constructor
  · rintro ⟨a, hcycle, haxes⟩
    have hplane : ∀ k : Fin n,
        listingPlane (hopfMap (a k)) = Submodule.span ℝ ({Ω (k - 1), Ω k} : Set ℍ) := by
      intro k
      have hAk := hopfMap_mapsTo_puncturedEyeSphere (hcycle k).1
      have hΩk1_mem : Ω (k - 1) ∈ listingPlane (hopfMap (a k)) := by
        have h := mem_listingPlane_right_of_span_saccadeAxis_eq (haxes (k - 1))
        rwa [sub_add_cancel] at h
      have hΩk_mem : Ω k ∈ listingPlane (hopfMap (a k)) :=
        mem_listingPlane_left_of_span_saccadeAxis_eq (haxes k)
      have hli2 := hconsec (k - 1)
      rw [sub_add_cancel] at hli2
      exact proposition_3_iii_listingPlane_eq_span hAk (hΩ (k - 1)) (hΩ k) hΩk1_mem hΩk_mem hli2
    refine ⟨?_, ?_⟩
    · intro k
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_three] at hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Function.comp_apply, Fin.succ_zero_eq_one, Matrix.vecHead, Matrix.vecTail] at hg
      have hAk1 := hopfMap_mapsTo_puncturedEyeSphere (hcycle (k + 1)).1
      have hN_pos := inner_listingNormal_quatI_pos hAk1
      rw [real_inner_comm] at hN_pos
      have hk1 : (k + 1) - 1 = k := add_sub_cancel_right k 1
      have h0_mem : g 0 • Ω k + g 1 • Ω (k + 1) ∈ listingPlane (hopfMap (a (k + 1))) := by
        rw [hplane (k + 1), hk1, Submodule.mem_span_pair]
        exact ⟨g 0, g 1, rfl⟩
      have h0_orth := (mem_listingPlane_iff.mp h0_mem).2
      have hhg : g 0 • Ω k + g 1 • Ω (k + 1) = (-g 2) • quatI := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hg
      rw [hhg, real_inner_smul_left] at h0_orth
      have hg2 : g 2 = 0 := by
        rcases mul_eq_zero.mp h0_orth with h | h
        · exact neg_eq_zero.mp h
        · linarith
      have hg' : g 0 • Ω k + g 1 • Ω (k + 1) = 0 := by
        calc g 0 • Ω k + g 1 • Ω (k + 1)
            = g 0 • Ω k + g 1 • Ω (k + 1) + g 2 • quatI := by rw [hg2, zero_smul, add_zero]
          _ = 0 := hg
      have h12 := Fintype.linearIndependent_iff.mp (hconsec k) ![g 0, g 1] (by
        rw [Fin.sum_univ_two]; exact hg')
      intro i; fin_cases i
      · exact h12 0
      · exact h12 1
      · exact hg2
    · intro k
      have hk1 : (k + 1) - 1 = k := add_sub_cancel_right k 1
      have hk2 : k + 2 = (k + 1) + 1 := by
        have h2 : (2 : Fin n) = 1 + 1 := by ext; simp [Fin.val_add]
        rw [h2, add_assoc]
      have hk2_sub : (k + 2) - 1 = k + 1 := by
        rw [hk2]; exact add_sub_cancel_right (k + 1) 1
      have hAk1 := hopfMap_mapsTo_puncturedEyeSphere (hcycle (k + 1)).1
      have hAk2 := hopfMap_mapsTo_puncturedEyeSphere (hcycle (k + 2)).1
      have hAk1_ne : hopfMap (a (k + 1)) ≠ hopfMap (a (k + 2)) := by
        intro heq
        rw [hk2] at heq
        exact (hcycle (k + 1)).2 (by rw [← listingSection_hopfMap (hcycle (k + 1)).1,
          ← listingSection_hopfMap (hcycle ((k + 1) + 1)).1, heq])
      have hpl₁ : listingPlane (hopfMap (a (k + 1))) =
          Submodule.span ℝ ({Ω k, Ω (k + 1)} : Set ℍ) := by
        rw [hplane (k + 1), hk1]
      have hpl₂ : listingPlane (hopfMap (a (k + 2))) =
          Submodule.span ℝ ({Ω (k + 1), Ω (k + 2)} : Set ℍ) := by
        rw [hplane (k + 2), hk2_sub]
      have hconsec_k1 : LinearIndependent ℝ ![Ω (k + 1), Ω (k + 2)] := by
        rw [hk2]; exact hconsec (k + 1)
      exact linearIndependent_triple_of_listingPlane_span hAk1 hAk2 hAk1_ne
        (hΩ (k + 1)) (hΩ (k + 2)) hpl₁ hpl₂ (hconsec k) hconsec_k1
  · intro hcond
    obtain ⟨a, hcycle, haxes, _, _⟩ := theorem_1_saccadicCycle_primaryFrame hn hΩ hcond
    exact ⟨a, hcycle, haxes⟩

/-- **Necessity counterexample for Theorem 1** (`samplepaper.tex:446-456`):
Three distinct points on the same gaze circle in `S⁺_L` (`a₀ = 1`, `a₁ = 4/5 + (3/5) k`,
`a₂ = 3/5 + (4/5) k`) form a valid saccadic 3-cycle with axes `[Ω₀] = [Ω₁] = [Ω₂] = ℝ k`
(`Ω₀ = Ω₁ = k`, `Ω₂ = -k`), yet `(Ω₀, Ω₁, i)` is linearly dependent (so
`CycleAxesCondition 3 Ω` fails). -/
theorem theorem_1_necessity_counterexample :
    ∃ (a Ω : Fin 3 → ℍ),
      IsSaccadicCycle 3 a ∧
      (∀ k : Fin 3, Ω k ∈ eyeSphere) ∧
      (∀ k : Fin 3,
        Submodule.span ℝ {saccadeAxis (hopfMap (a k)) (hopfMap (a (k + 1)))} =
          Submodule.span ℝ {Ω k}) ∧
      ¬ CycleAxesCondition 3 Ω := by
  let a0 : ℍ := 1
  let a1 : ℍ := ⟨4 / 5, 0, 0, 3 / 5⟩
  let a2 : ℍ := ⟨3 / 5, 0, 0, 4 / 5⟩
  let a : Fin 3 → ℍ := ![a0, a1, a2]
  let Ω : Fin 3 → ℍ := ![quatK, quatK, -quatK]
  have ha0 : a0 ∈ listingHemisphere := one_mem_listingHemisphere
  have ha1 : a1 ∈ listingHemisphere := by
    refine mem_listingHemisphere_iff.mpr ⟨?_, by simp [a1], by simp [a1]⟩
    simp [a1, Quaternion.normSq_def']; norm_num
  have ha2 : a2 ∈ listingHemisphere := by
    refine mem_listingHemisphere_iff.mpr ⟨?_, by simp [a2], by simp [a2]⟩
    simp [a2, Quaternion.normSq_def']; norm_num
  have ha01 : a0 ≠ a1 := by
    intro h
    have hk := congrArg QuaternionAlgebra.imK h
    simp [a0, a1] at hk
    norm_num at hk
  have ha12 : a1 ≠ a2 := by
    intro h
    have hk := congrArg QuaternionAlgebra.imK h
    simp [a1, a2] at hk
  have ha20 : a2 ≠ a0 := by
    intro h
    have hk := congrArg QuaternionAlgebra.imK h
    simp [a0, a2] at hk
  have hcycle : IsSaccadicCycle 3 a := by
    intro k; fin_cases k
    · exact ⟨ha0, ha01⟩
    · exact ⟨ha1, ha12⟩
    · exact ⟨ha2, ha20⟩
  have hΩ_eye : ∀ k : Fin 3, Ω k ∈ eyeSphere := by
    intro k; fin_cases k
    · exact quatK_mem_eyeSphere
    · exact quatK_mem_eyeSphere
    · refine mem_eyeSphere_iff.mpr ⟨by simp [Ω], by simp [Ω, Quaternion.normSq_def']⟩
  have haxes : ∀ k : Fin 3,
      Submodule.span ℝ {saccadeAxis (hopfMap (a k)) (hopfMap (a (k + 1)))} =
        Submodule.span ℝ {Ω k} := by
    intro k
    have hAk := hopfMap_mapsTo_puncturedEyeSphere (hcycle k).1
    have hAk1 := hopfMap_mapsTo_puncturedEyeSphere (hcycle (k + 1)).1
    have hAk_ne : hopfMap (a k) ≠ hopfMap (a (k + 1)) := fun heq ↦
      (hcycle k).2 (by rw [← listingSection_hopfMap (hcycle k).1,
        ← listingSection_hopfMap (hcycle (k + 1)).1, heq])
    have hcross_col : quatCross (listingNormal (hopfMap (a k)))
        (listingNormal (hopfMap (a (k + 1)))) ∈ Submodule.span ℝ {Ω k} := by
      rw [listingNormal_hopfMap (hcycle k).1, listingNormal_hopfMap (hcycle (k + 1)).1,
        Submodule.mem_span_singleton]
      fin_cases k
      · refine ⟨(3 / 5 : ℝ), ?_⟩
        ext <;> simp [Ω, a, a0, a1, quatCross_def]
      · refine ⟨(7 / 25 : ℝ), ?_⟩
        ext <;> simp [Ω, a, a1, a2, quatCross_def]
        norm_num
      · refine ⟨(4 / 5 : ℝ), ?_⟩
        ext <;> simp [Ω, a, a2, a0, quatCross_def]
    have hax_mem : saccadeAxis (hopfMap (a k)) (hopfMap (a (k + 1))) ∈ Submodule.span ℝ {Ω k} := by
      rw [saccadeAxis_def]
      exact Submodule.smul_mem _ _ hcross_col
    have hax_ne : saccadeAxis (hopfMap (a k)) (hopfMap (a (k + 1))) ≠ 0 := by
      intro h0
      have := (mem_eyeSphere_iff.mp (saccadeAxis_mem_eyeSphere hAk hAk1 hAk_ne)).2
      simp [h0] at this
    rw [Submodule.mem_span_singleton] at hax_mem
    rcases hax_mem with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := fun hc0 ↦ hax_ne (by rw [← hc, hc0, zero_smul])
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]; exact ⟨c, hc⟩
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      exact ⟨c⁻¹, by rw [← hc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]⟩
  refine ⟨a, Ω, hcycle, hΩ_eye, haxes, ?_⟩
  rintro ⟨hcond1, _⟩
  have h0 := hcond1 0
  rw [Fintype.linearIndependent_iff] at h0
  have h1 := h0 ![1, -1, 0] (by
    rw [Fin.sum_univ_three]
    simp [Ω])
  have := h1 0
  simp at this

/-! ### Lemma 1, Definition 4, Proposition 4, Theorem 2, and Corollary 1 -/

/-- **Lemma 1** (`samplepaper.tex:470-479`, `\label{crucial lemma}`):
For `a ∈ S⁺_L` and gaze direction `A = χ(a)`, the coordinates `(N_1, N_2, N_3)` of
`A`-Listing's normal `N_A` w.r.t. the primary frame `f^1 = (i, j, k)` and the moving frame
`f^a = (i^a, j^a, k^a)` are related by
`N_A = N_1 i + N_2 j + N_3 k = N_1 i^a - N_2 j^a - N_3 k^a`. -/
theorem lemma_1_listingNormal_primary_vs_moving {a : ℍ} (ha : a ∈ listingHemisphere) :
    let N := listingNormal (hopfMap a)
    let f := admissibleFrame a
    N = N.imI • quatI + N.imJ • quatJ + N.imK • quatK ∧
    N = N.imI • f 0 - N.imJ • f 1 - N.imK • f 2 := by
  rcases mem_listingHemisphere_iff.mp ha with ⟨hnsq, himI, _⟩
  have hsum : a.re ^ 2 + a.imJ ^ 2 + a.imK ^ 2 = 1 := by
    simp only [Quaternion.normSq_def', himI, zero_pow (by decide : 2 ≠ 0), add_zero] at hnsq
    linarith [sq a.re, sq a.imJ, sq a.imK]
  dsimp only
  rw [listingNormal_hopfMap ha]
  refine ⟨?_, ?_⟩
  · ext <;> simp [himI]
  · ext
    · simp only [admissibleFrame_def, quatAd_def, Quaternion.re_sub, Quaternion.re_smul,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
        quatI_re, quatI_imI, quatI_imJ, quatI_imK, quatJ_re, quatJ_imI, quatJ_imJ, quatJ_imK,
        quatK_re, quatK_imI, quatK_imJ, quatK_imK, standardFrame_zero, standardFrame_one,
        standardFrame_two, himI, smul_eq_mul]
      ring
    · simp only [admissibleFrame_def, quatAd_def, Quaternion.imI_sub, Quaternion.imI_smul,
        Quaternion.imI_mul, Quaternion.re_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
        quatI_re, quatI_imI, quatI_imJ, quatI_imK, quatJ_re, quatJ_imI, quatJ_imJ, quatJ_imK,
        quatK_re, quatK_imI, quatK_imJ, quatK_imK, standardFrame_zero, standardFrame_one,
        standardFrame_two, himI, smul_eq_mul]
      linear_combination (-a.re) * hsum
    · simp only [admissibleFrame_def, quatAd_def, Quaternion.imJ_sub, Quaternion.imJ_smul,
        Quaternion.imJ_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imK_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
        quatI_re, quatI_imI, quatI_imJ, quatI_imK, quatJ_re, quatJ_imI, quatJ_imJ, quatJ_imK,
        quatK_re, quatK_imI, quatK_imJ, quatK_imK, standardFrame_zero, standardFrame_one,
        standardFrame_two, himI, smul_eq_mul]
      linear_combination (-a.imK) * hsum
    · simp only [admissibleFrame_def, quatAd_def, Quaternion.imK_sub, Quaternion.imK_smul,
        Quaternion.imK_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
        quatI_re, quatI_imI, quatI_imJ, quatI_imK, quatJ_re, quatJ_imI, quatJ_imJ, quatJ_imK,
        quatK_re, quatK_imI, quatK_imJ, quatK_imK, standardFrame_zero, standardFrame_one,
        standardFrame_two, himI, smul_eq_mul]
      linear_combination (a.imJ) * hsum

/-- **Definition 4** (`samplepaper.tex:482-487`): With a unit vector `Ω ∈ S²_E`, associate the
moving vector map `σ_Ω : S⁺_L → S²_E`, `a ↦ Ω^a = Ad_a Ω = a * Ω * star a`. -/
def movingVector (Ω a : ℍ) : ℍ := quatAd a Ω

theorem movingVector_def (Ω a : ℍ) : movingVector Ω a = a * Ω * star a := by
  rw [movingVector, quatAd_def]

theorem movingVector_mem_eyeSphere {Ω a : ℍ} (hΩ : Ω ∈ eyeSphere) (ha : a ∈ unitQuatSphere) :
    movingVector Ω a ∈ eyeSphere :=
  quatAd_mem_eyeSphere ha hΩ

/-- Invariance of moving-vector coordinates in the moving frame `f^a` (`samplepaper.tex:489`):
for `a ∈ S³` and `Ω ∈ E³`, `⟪Ω^a, i^a⟫ = Ω.imI`, `⟪Ω^a, j^a⟫ = Ω.imJ`, `⟪Ω^a, k^a⟫ = Ω.imK`. -/
theorem movingVector_coords_admissibleFrame {Ω a : ℍ} (ha : a ∈ unitQuatSphere) :
    let f := admissibleFrame a
    ⟪movingVector Ω a, f 0⟫ = Ω.imI ∧
    ⟪movingVector Ω a, f 1⟫ = Ω.imJ ∧
    ⟪movingVector Ω a, f 2⟫ = Ω.imK := by
  have hnsq := mem_unitQuatSphere_iff.mp ha
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [movingVector_def, admissibleFrame_def, quatAd_def, Quaternion.inner_def]
    simp only [Quaternion.normSq_def'] at hnsq
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      standardFrame_zero, quatI_re, quatI_imI, quatI_imJ, quatI_imK]
    linear_combination Ω.imI * (a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 + 1) * hnsq
  · rw [movingVector_def, admissibleFrame_def, quatAd_def, Quaternion.inner_def]
    simp only [Quaternion.normSq_def'] at hnsq
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      standardFrame_one, quatJ_re, quatJ_imI, quatJ_imJ, quatJ_imK]
    linear_combination Ω.imJ * (a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 + 1) * hnsq
  · rw [movingVector_def, admissibleFrame_def, quatAd_def, Quaternion.inner_def]
    simp only [Quaternion.normSq_def'] at hnsq
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      standardFrame_two, quatK_re, quatK_imI, quatK_imJ, quatK_imK]
    linear_combination Ω.imK * (a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 + 1) * hnsq

/-- Reflection identity across `L_i = span(j, k)` (`samplepaper.tex:523-525`):
for `b ∈ S⁺_L` and `v ∈ L_{χ(b)}`, `Ad_{b⁻¹} v = i * v * i = S_{L_i}(v)` and
`Ad_{b⁻¹} v ∈ L_{χ(b⁻¹)}`. -/
theorem movingVector_star_eq_reflection_and_mem_listingPlane {b v : ℍ}
    (hb : b ∈ listingHemisphere) (hv : v ∈ listingPlane (hopfMap b)) :
    movingVector v (star b) = quatI * v * quatI ∧
      movingVector v (star b) ∈ listingPlane (hopfMap (star b)) := by
  rcases mem_listingHemisphere_iff.mp hb with ⟨hnsq, himI, _⟩
  rcases mem_listingPlane_iff.mp hv with ⟨hv_re, hv_N⟩
  rw [listingNormal_hopfMap hb] at hv_N
  have hsum : b.re ^ 2 + b.imJ ^ 2 + b.imK ^ 2 = 1 := by
    simp only [Quaternion.normSq_def', himI, zero_pow (by decide : 2 ≠ 0), add_zero] at hnsq
    linarith [sq b.re, sq b.imJ, sq b.imK]
  have hrefl : movingVector v (star b) = quatI * v * quatI := by
    rw [movingVector_def, star_star]
    ext
    · simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
        quatI_re, quatI_imI, quatI_imJ, quatI_imK, himI, hv_re]
      ring
    · simp only [Quaternion.imI_mul, Quaternion.re_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
        quatI_re, quatI_imI, quatI_imJ, quatI_imK, Quaternion.inner_def, himI, hv_re] at hv_N ⊢
      linear_combination (2 * b.re) * hv_N - v.imI * hsum
    · simp only [Quaternion.imJ_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imK_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
        quatI_re, quatI_imI, quatI_imJ, quatI_imK, Quaternion.inner_def, himI, hv_re] at hv_N ⊢
      linear_combination (-2 * b.imK) * hv_N + v.imJ * hsum
    · simp only [Quaternion.imK_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
        quatI_re, quatI_imI, quatI_imJ, quatI_imK, Quaternion.inner_def, himI, hv_re] at hv_N ⊢
      linear_combination (2 * b.imJ) * hv_N + v.imK * hsum
  refine ⟨hrefl, mem_listingPlane_iff.mpr ⟨?_, ?_⟩⟩
  · rw [hrefl]; simp [hv_re]
  · rw [hrefl, listingNormal_hopfMap (star_mem_listingHemisphere hb)]
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, quatI_re, quatI_imI, quatI_imJ, quatI_imK, himI, hv_re] at hv_N ⊢
    linarith

private lemma movingVector_movingVector_star {a : ℍ} (ha : a ∈ unitQuatSphere) (Ω : ℍ) :
    movingVector (movingVector Ω a) (star a) = Ω := by
  rw [movingVector_def, movingVector_def, star_star]
  calc star a * (a * Ω * star a) * a
      = (star a * a) * Ω * (star a * a) := by simp only [mul_assoc]
    _ = Ω := by rw [unitQuatSphere_star_mul ha]; simp

/-- Equivalence between `Π = span(Ω₁, Ω₂)` being a 2-plane not containing `i` and linear
independence of `(Ω₁, Ω₂, i)` (`samplepaper.tex:501`). -/
theorem linearIndependent_triple_quatI_iff {Ω₁ Ω₂ : ℍ} :
    (LinearIndependent ℝ ![Ω₁, Ω₂] ∧ quatI ∉ Submodule.span ℝ ({Ω₁, Ω₂} : Set ℍ)) ↔
      LinearIndependent ℝ ![Ω₁, Ω₂, quatI] := by
  refine ⟨fun ⟨h12, hnot⟩ ↦ ?_, fun hli ↦ ⟨linearIndependent_pair_of_triple hli, fun hmem ↦ ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Function.comp_apply,
      Fin.succ_zero_eq_one, Matrix.vecHead, Matrix.vecTail] at hg
    have hg2 : g 2 = 0 := by
      by_contra hg2_ne
      apply hnot
      rw [Submodule.mem_span_pair]
      refine ⟨-(g 0 / g 2), -(g 1 / g 2), ?_⟩
      have h1 : g 2 • quatI = (-g 0) • Ω₁ + (-g 1) • Ω₂ := by
        rw [neg_smul, neg_smul, ← neg_add]
        exact eq_neg_of_add_eq_zero_right hg
      calc (-(g 0 / g 2)) • Ω₁ + (-(g 1 / g 2)) • Ω₂
          = (g 2)⁻¹ • ((-g 0) • Ω₁ + (-g 1) • Ω₂) := by
              rw [smul_add, smul_smul, smul_smul]; congr 1 <;> congr 1 <;> ring
        _ = (g 2)⁻¹ • (g 2 • quatI) := by rw [h1]
        _ = quatI := by rw [smul_smul, inv_mul_cancel₀ hg2_ne, one_smul]
    have hg' : g 0 • Ω₁ + g 1 • Ω₂ = 0 := by
      calc g 0 • Ω₁ + g 1 • Ω₂
          = g 0 • Ω₁ + g 1 • Ω₂ + g 2 • quatI := by rw [hg2, zero_smul, add_zero]
        _ = 0 := hg
    have h01 := Fintype.linearIndependent_iff.mp h12 ![g 0,
      g 1] (by rw [Fin.sum_univ_two]; exact hg')
    intro i; fin_cases i
    · exact h01 0
    · exact h01 1
    · exact hg2
  · rw [Submodule.mem_span_pair] at hmem
    rcases hmem with ⟨c₁, c₂, hc⟩
    have hdep := Fintype.linearIndependent_iff.mp hli ![c₁, c₂, -1] (by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Function.comp_apply,
        Fin.succ_zero_eq_one, Matrix.vecHead, Matrix.vecTail]
      rw [hc, neg_smul, one_smul, add_neg_cancel])
    have h2 := hdep 2
    simp at h2

/-- **Proposition 4** (`samplepaper.tex:501-507`):
Assume `Ω₁, Ω₂ ∈ S²_E` span a plane `Π = span(Ω₁, Ω₂)` not containing `i` (equivalently
`(Ω₁, Ω₂, i)` is linearly independent). Then there exists a unique `a ∈ S⁺_L` (namely
`a = b⁻¹ = star b` where `L_{χ(b)} = Π`) such that `Π^a := span(Ω₁^a, Ω₂^a)` coincides with
`χ(a)`-Listing's plane `L_{χ(a)}`. -/
theorem proposition_4_unique_movingFrame_listingPlane {Ω₁ Ω₂ : ℍ}
    (hΩ₁ : Ω₁ ∈ eyeSphere) (hΩ₂ : Ω₂ ∈ eyeSphere)
    (hli : LinearIndependent ℝ ![Ω₁, Ω₂, quatI]) :
    ∃! a : ℍ, a ∈ listingHemisphere ∧
      listingPlane (hopfMap a) =
        Submodule.span ℝ ({movingVector Ω₁ a, movingVector Ω₂ a} : Set ℍ) := by
  obtain ⟨b, ⟨hb_hemi, hb_plane⟩, hb_uniq⟩ := existsUnique_listingPlane_eq_span hΩ₁ hΩ₂ hli
  let a : ℍ := star b
  have ha_hemi : a ∈ listingHemisphere := star_mem_listingHemisphere hb_hemi
  have hΩ₁_Lb : Ω₁ ∈ listingPlane (hopfMap b) := by
    rw [hb_plane]; exact Submodule.subset_span (by simp)
  have hΩ₂_Lb : Ω₂ ∈ listingPlane (hopfMap b) := by
    rw [hb_plane]; exact Submodule.subset_span (by simp)
  have hmov₁ := movingVector_star_eq_reflection_and_mem_listingPlane hb_hemi hΩ₁_Lb
  have hmov₂ := movingVector_star_eq_reflection_and_mem_listingPlane hb_hemi hΩ₂_Lb
  have hli2 : LinearIndependent ℝ ![Ω₁, Ω₂] := linearIndependent_pair_of_triple hli
  have hli_mov : LinearIndependent ℝ ![movingVector Ω₁ a, movingVector Ω₂ a] := by
    rw [Fintype.linearIndependent_iff] at hli2 ⊢
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, hmov₁.1, hmov₂.1] at hg
    have hconj : g 0 • Ω₁ + g 1 • Ω₂ = 0 := by
      have h := congrArg (fun x ↦ quatI * x * quatI) hg
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul] at h
      have hinv : ∀ x : ℍ, quatI * (quatI * x * quatI) * quatI = x := fun x ↦ by
        calc quatI * (quatI * x * quatI) * quatI
            = (quatI * quatI) * x * (quatI * quatI) := by simp only [mul_assoc]
          _ = (-1) * x * (-1) := by rw [quatI_mul_quatI]
          _ = x := by simp
      rw [hinv, hinv] at h
      exact h
    exact hli2 g (by rw [Fin.sum_univ_two]; exact hconj)
  have hA := hopfMap_mapsTo_puncturedEyeSphere ha_hemi
  have hmov₁_eye := movingVector_mem_eyeSphere hΩ₁ (listingHemisphere_subset_unitQuatSphere ha_hemi)
  have hmov₂_eye := movingVector_mem_eyeSphere hΩ₂ (listingHemisphere_subset_unitQuatSphere ha_hemi)
  refine ⟨a, ⟨ha_hemi, proposition_3_iii_listingPlane_eq_span hA hmov₁_eye hmov₂_eye
    hmov₁.2 hmov₂.2 hli_mov⟩, ?_⟩
  rintro a' ⟨ha'_hemi, ha'_plane⟩
  have hb'_hemi : star a' ∈ listingHemisphere := star_mem_listingHemisphere ha'_hemi
  have hu' := listingHemisphere_subset_unitQuatSphere ha'_hemi
  have hmov₁'_La' : movingVector Ω₁ a' ∈ listingPlane (hopfMap a') := by
    rw [ha'_plane]; exact Submodule.subset_span (by simp)
  have hmov₂'_La' : movingVector Ω₂ a' ∈ listingPlane (hopfMap a') := by
    rw [ha'_plane]; exact Submodule.subset_span (by simp)
  have hΩ₁_star : Ω₁ ∈ listingPlane (hopfMap (star a')) := by
    have h := (movingVector_star_eq_reflection_and_mem_listingPlane ha'_hemi hmov₁'_La').2
    rwa [movingVector_movingVector_star hu'] at h
  have hΩ₂_star : Ω₂ ∈ listingPlane (hopfMap (star a')) := by
    have h := (movingVector_star_eq_reflection_and_mem_listingPlane ha'_hemi hmov₂'_La').2
    rwa [movingVector_movingVector_star hu'] at h
  have hstar_eq : star a' = b := hb_uniq (star a') ⟨hb'_hemi,
    proposition_3_iii_listingPlane_eq_span (hopfMap_mapsTo_puncturedEyeSphere hb'_hemi)
      hΩ₁ hΩ₂ hΩ₁_star hΩ₂_star hli2⟩
  calc a' = star (star a') := (star_star a').symm
    _ = star b := by rw [hstar_eq]

/-- **Theorem 2** (`samplepaper.tex:508-529`):
A system `(Ω_1, ..., Ω_n)` of `n ≥ 3` unit vectors in `E³` satisfying `CycleAxesCondition n Ω`
defines the system of moving axes `([Ω_1^{a_1}], ..., [Ω_n^{a_n}])` for a unique saccadic
`n`-cycle `Sac(a_1, ..., a_{n+1})` (`a_1 = a_{n+1}`, `a_k ∈ S⁺_L`). Moreover, if
`span(Ω_n, Ω_1) = span(j, k)` then `a_1 = a_{n+1} = 1`. -/
theorem theorem_2_saccadicCycle_movingFrame {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {Ω : Fin n → ℍ} (hΩ : ∀ k : Fin n, Ω k ∈ eyeSphere)
    (hcond : CycleAxesCondition n Ω) :
    ∃ (a : Fin n → ℍ),
      IsSaccadicCycle n a ∧
      (∀ k : Fin n,
        Submodule.span ℝ {saccadeAxis (hopfMap (a k)) (hopfMap (a (k + 1)))} =
          Submodule.span ℝ {movingVector (Ω k) (a k)}) ∧
      (∀ k : Fin n, movingVector (Ω k) (a k) = movingVector (Ω k) (a (k + 1))) ∧
      (∀ a' : Fin n → ℍ,
        IsSaccadicCycle n a' →
        (∀ k : Fin n,
          Submodule.span ℝ {saccadeAxis (hopfMap (a' k)) (hopfMap (a' (k + 1)))} =
            Submodule.span ℝ {movingVector (Ω k) (a' k)}) →
        a' = a) ∧
      (Submodule.span ℝ ({Ω ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩, Ω 0} : Set ℍ) =
          Submodule.span ℝ ({quatJ, quatK} : Set ℍ) →
        a 0 = 1) := by
  obtain ⟨b, hb_cycle, hb_axes, hb_uniq, hb_spec⟩ :=
    theorem_1_saccadicCycle_primaryFrame hn hΩ hcond
  have hΩk_in_bk : ∀ k : Fin n, Ω k ∈ listingPlane (hopfMap (b k)) :=
    fun k ↦ mem_listingPlane_left_of_span_saccadeAxis_eq (hb_axes k)
  have hΩk_in_bk1 : ∀ k : Fin n, Ω k ∈ listingPlane (hopfMap (b (k + 1))) :=
    fun k ↦ mem_listingPlane_right_of_span_saccadeAxis_eq (hb_axes k)
  let a : Fin n → ℍ := fun k ↦ star (b k)
  have ha_hemi : ∀ k : Fin n, a k ∈ listingHemisphere :=
    fun k ↦ star_mem_listingHemisphere (hb_cycle k).1
  have ha_ne : ∀ k : Fin n, a k ≠ a (k + 1) := fun k heq ↦
    (hb_cycle k).2 (by rw [← star_star (b k), ← star_star (b (k + 1))]; exact congrArg star heq)
  have hcycle : IsSaccadicCycle n a := fun k ↦ ⟨ha_hemi k, ha_ne k⟩
  have hmov_eq : ∀ k : Fin n, movingVector (Ω k) (a k) = movingVector (Ω k) (a (k + 1)) := fun k ↦
    (movingVector_star_eq_reflection_and_mem_listingPlane (hb_cycle k).1 (hΩk_in_bk k)).1.trans
      (movingVector_star_eq_reflection_and_mem_listingPlane (hb_cycle (k + 1)).1
        (hΩk_in_bk1 k)).1.symm
  have haxes : ∀ k : Fin n,
      Submodule.span ℝ {saccadeAxis (hopfMap (a k)) (hopfMap (a (k + 1)))} =
        Submodule.span ℝ {movingVector (Ω k) (a k)} := by
    intro k
    have hAk := hopfMap_mapsTo_puncturedEyeSphere (ha_hemi k)
    have hAk1 := hopfMap_mapsTo_puncturedEyeSphere (ha_hemi (k + 1))
    have hAk_ne : hopfMap (a k) ≠ hopfMap (a (k + 1)) := fun heq ↦
      ha_ne k (by rw [← listingSection_hopfMap (ha_hemi k),
        ← listingSection_hopfMap (ha_hemi (k + 1)), heq])
    have hmem2 := (movingVector_star_eq_reflection_and_mem_listingPlane (hb_cycle (k + 1)).1
      (hΩk_in_bk1 k)).2
    rw [← hmov_eq k] at hmem2
    exact span_saccadeAxis_eq_span_of_mem_listingPlane hAk hAk1 hAk_ne
      (movingVector_mem_eyeSphere (hΩ k) (listingHemisphere_subset_unitQuatSphere (ha_hemi k)))
      (movingVector_star_eq_reflection_and_mem_listingPlane (hb_cycle k).1 (hΩk_in_bk k)).2 hmem2
  refine ⟨a, hcycle, haxes, hmov_eq, ?_, ?_⟩
  · intro a' hcycle' haxes'
    let b' : Fin n → ℍ := fun k ↦ star (a' k)
    have hb'_cycle : IsSaccadicCycle n b' := fun k ↦
      ⟨star_mem_listingHemisphere (hcycle' k).1, fun heq ↦
        (hcycle' k).2 (by
          rw [← star_star (a' k), ← star_star (a' (k + 1))]
          exact congrArg star heq)⟩
    have hb'_axes : ∀ k : Fin n,
        Submodule.span ℝ {saccadeAxis (hopfMap (b' k)) (hopfMap (b' (k + 1)))} =
          Submodule.span ℝ {Ω k} := by
      intro k
      have hmov_in_La'k := mem_listingPlane_left_of_span_saccadeAxis_eq (haxes' k)
      have hmov_in_La'k1 := mem_listingPlane_right_of_span_saccadeAxis_eq (haxes' k)
      have hstar := movingVector_movingVector_star
        (listingHemisphere_subset_unitQuatSphere (hcycle' k).1) (Ω k)
      have hΩk_in_Lb'k : Ω k ∈ listingPlane (hopfMap (b' k)) := by
        have h := (movingVector_star_eq_reflection_and_mem_listingPlane (hcycle' k).1
          hmov_in_La'k).2
        rwa [hstar] at h
      have hΩk_in_Lb'k1 : Ω k ∈ listingPlane (hopfMap (b' (k + 1))) := by
        have h1 := (movingVector_star_eq_reflection_and_mem_listingPlane (hcycle' (k + 1)).1
          hmov_in_La'k1).1
        have h2 := (movingVector_star_eq_reflection_and_mem_listingPlane (hcycle' (k + 1)).1
          hmov_in_La'k1).2
        have hrefl_k := (movingVector_star_eq_reflection_and_mem_listingPlane (hcycle' k).1
          hmov_in_La'k).1
        have hback : movingVector (movingVector (Ω k) (a' k)) (star (a' (k + 1))) = Ω k :=
          h1.trans (hrefl_k.symm.trans hstar)
        rwa [hback] at h2
      have hBk' := hopfMap_mapsTo_puncturedEyeSphere (hb'_cycle k).1
      have hBk1' := hopfMap_mapsTo_puncturedEyeSphere (hb'_cycle (k + 1)).1
      have hBk'_ne : hopfMap (b' k) ≠ hopfMap (b' (k + 1)) := fun heq ↦
        (hb'_cycle k).2 (by rw [← listingSection_hopfMap (hb'_cycle k).1,
          ← listingSection_hopfMap (hb'_cycle (k + 1)).1, heq])
      exact span_saccadeAxis_eq_span_of_mem_listingPlane hBk' hBk1' hBk'_ne (hΩ k)
        hΩk_in_Lb'k hΩk_in_Lb'k1
    have hb'_eq : b' = b := hb_uniq b' hb'_cycle hb'_axes
    funext k
    have hk := congrFun hb'_eq k
    dsimp [b'] at hk
    calc a' k = star (star (a' k)) := (star_star (a' k)).symm
      _ = star (b k) := by rw [hk]
  · intro hspan0
    have hhopf0 : hopfMap (b 0) = quatI := hb_spec hspan0
    have hb0 : b 0 = 1 := by
      calc b 0 = listingSection (hopfMap (b 0)) := (listingSection_hopfMap (hb_cycle 0).1).symm
        _ = listingSection quatI := by rw [hhopf0]
        _ = 1 := listingSection_quatI
    simp [a, hb0]

/-- **Theorem 2 (full `↔` under distinct consecutive axes)** (`samplepaper.tex:508-516`):
When consecutive axes `[Ω_{k-1}] ≠ [Ω_k]` are distinct, a saccadic `n`-cycle (`n ≥ 3`) with
moving-frame axes `([Ω_1^{a_1}], ..., [Ω_n^{a_n}])` exists if and only if
`CycleAxesCondition n Ω`. -/
theorem theorem_2_iff_of_consecutive_axes_linIndep {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {Ω : Fin n → ℍ} (hΩ : ∀ k : Fin n, Ω k ∈ eyeSphere)
    (hconsec : ∀ k : Fin n, LinearIndependent ℝ ![Ω k, Ω (k + 1)]) :
    (∃ a : Fin n → ℍ, IsSaccadicCycle n a ∧
      ∀ k : Fin n,
        Submodule.span ℝ {saccadeAxis (hopfMap (a k)) (hopfMap (a (k + 1)))} =
          Submodule.span ℝ {movingVector (Ω k) (a k)}) ↔
      CycleAxesCondition n Ω := by
  constructor
  · rintro ⟨a, hcycle, haxes⟩
    rw [← theorem_1_iff_of_consecutive_axes_linIndep hn hΩ hconsec]
    let b : Fin n → ℍ := fun k ↦ star (a k)
    have hb_cycle : IsSaccadicCycle n b := fun k ↦
      ⟨star_mem_listingHemisphere (hcycle k).1, fun heq ↦
        (hcycle k).2 (by rw [← star_star (a k), ← star_star (a (k + 1))]; exact congrArg star heq)⟩
    refine ⟨b, hb_cycle, ?_⟩
    intro k
    have hmov_in_Lak := mem_listingPlane_left_of_span_saccadeAxis_eq (haxes k)
    have hmov_in_Lak1 := mem_listingPlane_right_of_span_saccadeAxis_eq (haxes k)
    have hstar := movingVector_movingVector_star
      (listingHemisphere_subset_unitQuatSphere (hcycle k).1) (Ω k)
    have hΩk_in_Lbk : Ω k ∈ listingPlane (hopfMap (b k)) := by
      have h := (movingVector_star_eq_reflection_and_mem_listingPlane (hcycle k).1 hmov_in_Lak).2
      rwa [hstar] at h
    have hΩk_in_Lbk1 : Ω k ∈ listingPlane (hopfMap (b (k + 1))) := by
      have h1 := (movingVector_star_eq_reflection_and_mem_listingPlane (hcycle (k + 1)).1
        hmov_in_Lak1).1
      have h2 := (movingVector_star_eq_reflection_and_mem_listingPlane (hcycle (k + 1)).1
        hmov_in_Lak1).2
      have hrefl_k := (movingVector_star_eq_reflection_and_mem_listingPlane (hcycle k).1
        hmov_in_Lak).1
      have hback : movingVector (movingVector (Ω k) (a k)) (star (a (k + 1))) = Ω k :=
        h1.trans (hrefl_k.symm.trans hstar)
      rwa [hback] at h2
    have hBk := hopfMap_mapsTo_puncturedEyeSphere (hb_cycle k).1
    have hBk1 := hopfMap_mapsTo_puncturedEyeSphere (hb_cycle (k + 1)).1
    have hBk_ne : hopfMap (b k) ≠ hopfMap (b (k + 1)) := fun heq ↦
      (hb_cycle k).2 (by rw [← listingSection_hopfMap (hb_cycle k).1,
        ← listingSection_hopfMap (hb_cycle (k + 1)).1, heq])
    exact span_saccadeAxis_eq_span_of_mem_listingPlane hBk hBk1 hBk_ne (hΩ k)
      hΩk_in_Lbk hΩk_in_Lbk1
  · intro hcond
    obtain ⟨a, hcycle, haxes, _, _, _⟩ := theorem_2_saccadicCycle_movingFrame hn hΩ hcond
    exact ⟨a, hcycle, haxes⟩

/-- **Necessity counterexample for Theorem 2** (`samplepaper.tex:508-516`):
Taking `b k = star (a k)` for the 3-cycle `a` of `theorem_1_necessity_counterexample` and the
same unit vectors `Ω = ![k, k, -k]` yields a valid saccadic 3-cycle `b` in `S⁺_L` with moving
axes `[Ω_k^{b_k}]` (`Ω₀ = Ω₁ = k`, `Ω₂ = -k`), yet `CycleAxesCondition 3 Ω` fails. -/
theorem theorem_2_necessity_counterexample :
    ∃ (b Ω : Fin 3 → ℍ),
      IsSaccadicCycle 3 b ∧
      (∀ k : Fin 3, Ω k ∈ eyeSphere) ∧
      (∀ k : Fin 3,
        Submodule.span ℝ {saccadeAxis (hopfMap (b k)) (hopfMap (b (k + 1)))} =
          Submodule.span ℝ {movingVector (Ω k) (b k)}) ∧
      ¬ CycleAxesCondition 3 Ω := by
  obtain ⟨a, Ω, ha_cycle, hΩ_eye, ha_axes, hnot_cond⟩ := theorem_1_necessity_counterexample
  let b : Fin 3 → ℍ := fun k ↦ star (a k)
  have hb_cycle : IsSaccadicCycle 3 b := fun k ↦
    ⟨star_mem_listingHemisphere (ha_cycle k).1, fun heq ↦
      (ha_cycle k).2 (by rw [← star_star (a k), ← star_star (a (k + 1))]; exact congrArg star heq)⟩
  have haxes : ∀ k : Fin 3,
      Submodule.span ℝ {saccadeAxis (hopfMap (b k)) (hopfMap (b (k + 1)))} =
        Submodule.span ℝ {movingVector (Ω k) (b k)} := by
    intro k
    have hΩk_Lak := mem_listingPlane_left_of_span_saccadeAxis_eq (ha_axes k)
    have hΩk_Lak1 := mem_listingPlane_right_of_span_saccadeAxis_eq (ha_axes k)
    have hrefl1 := movingVector_star_eq_reflection_and_mem_listingPlane (ha_cycle k).1 hΩk_Lak
    have hrefl2 := movingVector_star_eq_reflection_and_mem_listingPlane (ha_cycle (k + 1)).1
      hΩk_Lak1
    have hmov_eq : movingVector (Ω k) (b k) = movingVector (Ω k) (b (k + 1)) :=
      hrefl1.1.trans hrefl2.1.symm
    have hmem2 := hrefl2.2
    rw [← hmov_eq] at hmem2
    have hBk := hopfMap_mapsTo_puncturedEyeSphere (hb_cycle k).1
    have hBk1 := hopfMap_mapsTo_puncturedEyeSphere (hb_cycle (k + 1)).1
    have hBk_ne : hopfMap (b k) ≠ hopfMap (b (k + 1)) := fun heq ↦
      (hb_cycle k).2 (by rw [← listingSection_hopfMap (hb_cycle k).1,
        ← listingSection_hopfMap (hb_cycle (k + 1)).1, heq])
    exact span_saccadeAxis_eq_span_of_mem_listingPlane hBk hBk1 hBk_ne
      (movingVector_mem_eyeSphere (hΩ_eye k)
        (listingHemisphere_subset_unitQuatSphere (hb_cycle k).1))
      hrefl1.2 hmem2
  exact ⟨b, Ω, hb_cycle, hΩ_eye, haxes, hnot_cond⟩

/-- **Corollary 1** (`samplepaper.tex:531-539`):
For a saccadic `n`-cycle `Sac(a_1, ..., a_{n+1})` generated by moving axes `(Ω_1, ..., Ω_n)` as
in Theorem 2, the coordinates of the `m`-th moving axis vector `Ω_mov := Ω_m^{a_m}` w.r.t. the
moving frame `f^{a_m}` and the primary frame `f^1 = (i, j, k)` are
`Ω_mov_{f^{a_m}} = ((Ω_m).imI, (Ω_m).imJ, (Ω_m).imK)` and
`Ω_mov_{f^1} = (-(Ω_m).imI, (Ω_m).imJ, (Ω_m).imK)`. -/
theorem corollary_1_movingAxis_coordinates {n : ℕ} [NeZero n]
    {a Ω : Fin n → ℍ} (hcycle : IsSaccadicCycle n a)
    (hΩ : ∀ k : Fin n, Ω k ∈ eyeSphere)
    (haxes : ∀ k : Fin n,
      Submodule.span ℝ {saccadeAxis (hopfMap (a k)) (hopfMap (a (k + 1)))} =
        Submodule.span ℝ {movingVector (Ω k) (a k)})
    (m : Fin n) :
    let Ω_mov := movingVector (Ω m) (a m)
    let f_mov := admissibleFrame (a m)
    (⟪Ω_mov, f_mov 0⟫, ⟪Ω_mov, f_mov 1⟫, ⟪Ω_mov, f_mov 2⟫) =
      ((Ω m).imI, (Ω m).imJ, (Ω m).imK) ∧
    (⟪Ω_mov, quatI⟫, ⟪Ω_mov, quatJ⟫, ⟪Ω_mov, quatK⟫) =
      (-(Ω m).imI, (Ω m).imJ, (Ω m).imK) := by
  have ha_m := (hcycle m).1
  have hu_m := listingHemisphere_subset_unitQuatSphere ha_m
  have hmov_in_Lam := mem_listingPlane_left_of_span_saccadeAxis_eq (haxes m)
  have hrefl : movingVector (Ω m) (a m) = quatI * Ω m * quatI := by
    have h := (movingVector_star_eq_reflection_and_mem_listingPlane ha_m hmov_in_Lam).1
    rw [movingVector_movingVector_star hu_m] at h
    calc movingVector (Ω m) (a m)
        = (quatI * quatI) * movingVector (Ω m) (a m) * (quatI * quatI) := by
            rw [quatI_mul_quatI]; simp
      _ = quatI * (quatI * movingVector (Ω m) (a m) * quatI) * quatI := by
            simp only [mul_assoc]
      _ = quatI * Ω m * quatI := by rw [← h]
  have hcoords := movingVector_coords_admissibleFrame (Ω := Ω m) hu_m
  dsimp only
  refine ⟨?_, ?_⟩
  · ext
    · exact hcoords.1
    · exact hcoords.2.1
    · exact hcoords.2.2
  · rw [hrefl]
    have hre := (mem_eyeSphere_iff.mp (hΩ m)).1
    ext
    · simp [Quaternion.inner_def, hre]
    · simp [Quaternion.inner_def, hre]
    · simp [Quaternion.inner_def, hre]

/-- Unconditional non-degenerate joint-hypothesis witness for Theorems 1 and 2 (`n = 3`),
satisfying `Ω k ∈ S²_E`, `CycleAxesCondition 3 Ω`, distinct consecutive axes
`LinearIndependent ℝ ![Ω k, Ω (k + 1)]`, and the primary-frame specialization
`span(Ω_3, Ω_1) = span(j, k)` (`samplepaper.tex:446-459, 508-516`). -/
theorem theorem_1_and_2_nondegenerate_witness :
    ∃ (Ω : Fin 3 → ℍ),
      (∀ k : Fin 3, Ω k ∈ eyeSphere) ∧
      CycleAxesCondition 3 Ω ∧
      (∀ k : Fin 3, LinearIndependent ℝ ![Ω k, Ω (k + 1)]) ∧
      Submodule.span ℝ ({Ω ⟨2, by decide⟩, Ω 0} : Set ℍ) =
        Submodule.span ℝ ({quatJ, quatK} : Set ℍ) := by
  let Ω : Fin 3 → ℍ :=
    ![quatJ, (1 / 3 : ℝ) • quatI + (2 / 3 : ℝ) • quatJ + (2 / 3 : ℝ) • quatK, quatK]
  have hΩ : ∀ k : Fin 3, Ω k ∈ eyeSphere := by
    intro k
    fin_cases k
    · exact quatJ_mem_eyeSphere
    · refine mem_eyeSphere_iff.mpr ⟨by simp [Ω], ?_⟩
      simp [Ω, Quaternion.normSq_def']
      norm_num
    · exact quatK_mem_eyeSphere
  have hcond : CycleAxesCondition 3 Ω := by
    refine ⟨?_, ?_⟩
    · intro k
      fin_cases k <;>
        · rw [Fintype.linearIndependent_iff]
          intro g hg
          rw [Fin.sum_univ_three] at hg
          have hi := congrArg QuaternionAlgebra.imI hg
          have hj := congrArg QuaternionAlgebra.imJ hg
          have hk := congrArg QuaternionAlgebra.imK hg
          simp [Ω] at hi hj hk
          have hg0 : g 0 = 0 := by linarith
          have hg1 : g 1 = 0 := by linarith
          have hg2 : g 2 = 0 := by linarith
          intro i
          fin_cases i <;> assumption
    · intro k
      fin_cases k <;>
        · rw [Fintype.linearIndependent_iff]
          intro g hg
          rw [Fin.sum_univ_three] at hg
          have hi := congrArg QuaternionAlgebra.imI hg
          have hj := congrArg QuaternionAlgebra.imJ hg
          have hk := congrArg QuaternionAlgebra.imK hg
          simp [Ω] at hi hj hk
          have hg0 : g 0 = 0 := by linarith
          have hg1 : g 1 = 0 := by linarith
          have hg2 : g 2 = 0 := by linarith
          intro i
          fin_cases i <;> assumption
  have hconsec : ∀ k : Fin 3, LinearIndependent ℝ ![Ω k, Ω (k + 1)] :=
    fun k ↦ linearIndependent_pair_of_triple (hcond.1 k)
  have hspan :
      Submodule.span ℝ ({Ω ⟨2, by decide⟩, Ω 0} : Set ℍ) =
        Submodule.span ℝ ({quatJ, quatK} : Set ℍ) := by
    have h0 : Ω 0 = quatJ := rfl
    have h2 : Ω ⟨2, by decide⟩ = quatK := rfl
    rw [h2, h0, Set.pair_comm]
  exact ⟨Ω, hΩ, hcond, hconsec, hspan⟩

end Papers.arxiv_2306_15074
