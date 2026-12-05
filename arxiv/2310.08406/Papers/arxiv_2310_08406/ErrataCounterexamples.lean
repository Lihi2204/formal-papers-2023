module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Numair Sani, Atalanti A. Mastakouri,
   "Tightening Bounds on Probabilities of Causation By Merging Datasets", arXiv:2310.08406 (v1),
   https://arxiv.org/abs/2310.08406. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08406.MaxOperatorDelta
public import Papers.arxiv_2310_08406.ScmRealization

/-!
# Genuine-SCM Counterexamples to Source Prose Remarks and Typographical Slips

This module constructs explicit `ColliderSCM`, `TridentSCM`, and `ConfoundedTridentSCM` witnesses
via `exists_colliderSCM_realization`, `exists_tridentSCM_realization`, and
`exists_confoundedTridentSCM_realization` satisfying every standing positivity and causal-graph
assumption, disproving eight literal source claims and prose remarks in `arXiv:2310.08406v1` under
standard Lean axioms:

- `counterexample_thm1_tightening_remark` (`sections/borrowing-information.tex:84`)
- `counterexample_thm6_tightening_remark` (`sections/merging-observational-experimental.tex:65`)
- `counterexample_lemma5_literal_tightening`
  (`sections/merging-observational-experimental.tex:34`)
- `counterexample_thm6_lower_bound_typo`
  (`sections/merging-observational-experimental.tex:57-58`)
- `counterexample_appendix_remark29` (`Appendix/appendix_main.tex:506-508`)
- `counterexample_appendix_remark32` (`Appendix/appendix_main.tex:544-546`)
- `counterexample_lem_all_right_extreme_strict` (`Appendix/appendix_main.tex:559-576`)
- `counterexample_lem_all_left_extreme_strict` (`Appendix/appendix_main.tex:578-594`)

All eight theorems in this module serve as formal counterexample witnesses to the corresponding
entries under `## Formalization Notes` in `Papers/arxiv_2310_08406/README.md`.
-/

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2310_08406

public section

section PrivateHelpers

private lemma isMergedCollider_of_realizations {N : ℕ} {ΩT ΩE : Type*}
    [MeasurableSpace ΩT] [MeasurableSpace ΩE]
    {𝒰T 𝒰E : Fin 3 → Type*} [∀ v, MeasurableSpace (𝒰T v)] [∀ v, MeasurableSpace (𝒰E v)]
    {T : ColliderSCM N ΩT 𝒰T} {E : ColliderSCM N ΩE 𝒰E}
    {pxT pxE δX : ℝ} {py : Fin (N + 1) → ℝ} {z : Bool → Fin (N + 1) → ℝ}
    (hTpX : T.pX = pxT) (hEpX : E.pX = pxE) (hδ : pxE = pxT + δX)
    (hTpY : ∀ i, T.pY i = py i) (hEpY : ∀ i, E.pY i = py i)
    (hTz : ∀ b i, T.zCond b i = z b i) (hEz : ∀ b i, E.zCond b i = z b i) :
    IsMergedCollider T E δX := by
  rw [isMergedCollider_iff]
  refine ⟨fun i ↦ (hEpY i).trans (hTpY i).symm, by rw [hEpX, hTpX, hδ], fun b i ↦ ?_⟩
  rw [← E.zCond_eq_Z_joint b i, ← T.zCond_eq_Z_joint b i, hEz b i, hTz b i]

private lemma isMergedTrident_of_realizations {N M_dim : ℕ} {ΩT ΩE : Type*}
    [MeasurableSpace ΩT] [MeasurableSpace ΩE]
    {𝒰T 𝒰E : Fin 4 → Type*} [∀ v, MeasurableSpace (𝒰T v)] [∀ v, MeasurableSpace (𝒰E v)]
    {T : TridentSCM N M_dim ΩT 𝒰T} {E : ConfoundedTridentSCM N M_dim ΩE 𝒰E}
    {px : ℝ} {qx δX : Fin (M_dim + 1) → ℝ} {py : Fin (N + 1) → ℝ}
    {pC : Fin (M_dim + 1) → ℝ} {z : Bool → Fin (N + 1) → Fin (M_dim + 1) → ℝ}
    (hTpX : T.pX = px) (hEpX : ∀ c, E.pX_cond c = qx c) (hδ : ∀ c, qx c = px + δX c)
    (hTpY : ∀ i, T.pY i = py i) (hEpY : ∀ i, E.pY i = py i)
    (hTpC : ∀ c, T.pC c = pC c) (hEpC : ∀ c, E.pC c = pC c)
    (hTz : ∀ b i c, T.zCond b i c = z b i c) (hEz : ∀ b i c, E.zCond b i c = z b i c) :
    IsMergedTrident T E δX := by
  rw [isMergedTrident_iff]
  refine ⟨fun i ↦ (hEpY i).trans (hTpY i).symm, fun c ↦ (hEpC c).trans (hTpC c).symm,
    fun c ↦ by rw [hEpX c, hTpX, hδ c], fun b i c ↦ ?_⟩
  rw [← E.zCond_eq_Z_joint b i c, ← T.zCond_eq_Z_joint b i c, hEz b i c, hTz b i c]

private lemma exists_mergedCollider_pair_realization {N : ℕ} {px : ℝ}
    {py : Fin (N + 1) → ℝ} {z : Bool → Fin (N + 1) → ℝ}
    (hpx0 : 0 < px) (hpx1 : px < 1)
    (hpy0 : ∀ i, 0 < py i) (hpy1 : ∑ i : Fin (N + 1), py i = 1)
    (hz : ∀ b i, 0 ≤ z b i ∧ z b i ≤ 1) :
    ∃ (ΩT : Type) (_ : MeasurableSpace ΩT) (𝒰T : Fin 3 → Type) (_ : ∀ v, MeasurableSpace (𝒰T v))
      (ΩE : Type) (_ : MeasurableSpace ΩE) (𝒰E : Fin 3 → Type) (_ : ∀ v, MeasurableSpace (𝒰E v))
      (T : ColliderSCM N ΩT 𝒰T) (E : ColliderSCM N ΩE 𝒰E),
      IsMergedCollider T E 0 ∧
        T.pX = px ∧ E.pX = px ∧
        (∀ i, T.pY i = py i) ∧ (∀ i, E.pY i = py i) ∧
        (∀ b i, T.zCond b i = z b i) ∧ (∀ b i, E.zCond b i = z b i) := by
  rcases exists_colliderSCM_realization hpx0 hpx1 hpy0 hpy1 hz true with
    ⟨ΩT, mΩT, 𝒰T, m𝒰T, T, hTpX, hTpY, hTz, _⟩
  rcases exists_colliderSCM_realization hpx0 hpx1 hpy0 hpy1 hz true with
    ⟨ΩE, mΩE, 𝒰E, m𝒰E, E, hEpX, hEpY, hEz, _⟩
  exact ⟨ΩT, mΩT, 𝒰T, m𝒰T, ΩE, mΩE, 𝒰E, m𝒰E, T, E,
    isMergedCollider_of_realizations hTpX hEpX (by simp) hTpY hEpY hTz hEz,
    hTpX, hEpX, hTpY, hEpY, hTz, hEz⟩

private lemma trident_dawidLowerBound_eq {N M_dim : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {𝒰 : Fin 4 → Type*} [∀ v, MeasurableSpace (𝒰 v)] (S : TridentSCM N M_dim Ω 𝒰) :
    dawidLowerBound S.P S.X S.Z S.C =
      ∑ c : Fin (M_dim + 1), S.pC c * max 0 (S.pTC true c - S.pTC false c) := by
  rw [dawidLowerBound_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← S.pC_def, ← S.pTC_def true c, ← S.pTC_def false c]

private lemma trident_dawidUpperDefect_eq {N M_dim : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {𝒰 : Fin 4 → Type*} [∀ v, MeasurableSpace (𝒰 v)] (S : TridentSCM N M_dim Ω 𝒰) :
    dawidUpperDefect S.P S.X S.Z S.C =
      ∑ c : Fin (M_dim + 1), S.pC c * max 0 (S.pTC true c - (1 - S.pTC false c)) := by
  have := S.prob
  rw [dawidUpperDefect_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have : IsProbabilityMeasure (S.P[|{ω | S.X ω = false ∧ S.C ω = c}]) :=
    cond_isProbabilityMeasure (S.pos_inter_X_C false c)
  have hcompl :
      (S.P[|{ω | S.X ω = false ∧ S.C ω = c}]).real {ω | S.Z ω = false} =
        1 - S.pTC false c := by
    rw [S.pTC_def false c]
    exact prob_real_false_eq_one_sub _ S.measurable_Z
  rw [← S.pC_def, ← S.pTC_def true c, hcompl]

private lemma fin2_dist_of_eq {p : Fin 2 → ℝ} {a b : ℝ} (hp : p = ![a, b])
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (∀ i : Fin 2, 0 < p i) ∧ ∑ i : Fin 2, p i = 1 := by
  rw [hp]
  refine ⟨Fin.forall_fin_two.mpr ⟨by simpa using ha, by simpa using hb⟩, ?_⟩
  rw [Fin.sum_univ_two]
  simpa using hab

private lemma bool_fin2_mem_Ioo {z : Bool → Fin 2 → ℝ} {a₀ a₁ b₀ b₁ : ℝ}
    (hF : z false = ![a₀, a₁]) (hT : z true = ![b₀, b₁])
    (ha₀ : 0 < a₀ ∧ a₀ < 1) (ha₁ : 0 < a₁ ∧ a₁ < 1)
    (hb₀ : 0 < b₀ ∧ b₀ < 1) (hb₁ : 0 < b₁ ∧ b₁ < 1) :
    ∀ b (i : Fin 2), 0 < z b i ∧ z b i < 1 := by
  intro b i
  cases b <;> refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ Fin.elim0 k) j) i
  · rw [hF]; simpa using ha₀
  · rw [hF]; simpa using ha₁
  · rw [hT]; simpa using hb₀
  · rw [hT]; simpa using hb₁

end PrivateHelpers

section Counterexamples

/-- Counterexample to the literal upper-bound tightening remark following `thm:binary-case`
(`sections/borrowing-information.tex:84`): even when one stratum `p^E_{10}` exceeds
`max (1 - p_x) p_x` and the other `p^E_{11}` lies strictly inside `(min (1 - p_x) p_x,
max (1 - p_x) p_x)`, the merged upper bound can still equal the Tian--Pearl upper bound. -/
theorem counterexample_thm1_tightening_remark :
    ∃ (ΩT : Type) (_ : MeasurableSpace ΩT) (𝒰T : Fin 3 → Type) (_ : ∀ v, MeasurableSpace (𝒰T v))
      (ΩE : Type) (_ : MeasurableSpace ΩE) (𝒰E : Fin 3 → Type) (_ : ∀ v, MeasurableSpace (𝒰E v))
      (T : ColliderSCM 1 ΩT 𝒰T) (E : ColliderSCM 1 ΩE 𝒰E),
      IsMergedCollider T E 0 ∧
        (∃ i : Fin 2, max (1 - T.pX) T.pX < E.pE i) ∧
        (∃ j : Fin 2, ¬ (max (1 - T.pX) T.pX < E.pE j) ∧ ¬ (E.pE j < min (1 - T.pX) T.pX)) ∧
        min (T.pT true - ∑ i : Fin 2, phiTerm T.pX (T.pY i) (E.pE i))
            ((1 - T.pT false) - ∑ i : Fin 2, thetaTerm T.pX (T.pY i) (E.pE i)) =
          min (T.pT true) (1 - T.pT false) := by
  let px : ℝ := 3 / 5
  let py : Fin 2 → ℝ := ![3 / 10, 7 / 10]
  let z : Bool → Fin 2 → ℝ := fun | false => ![1, 2 / 5] | true => ![1, 7 / 10]
  have hpy0 : ∀ i : Fin 2, 0 < py i :=
    Fin.forall_fin_two.mpr ⟨by simp [py], by simp [py]⟩
  have hpy1 : ∑ i : Fin 2, py i = 1 := by
    rw [Fin.sum_univ_two]; simp [py]; norm_num
  have hz : ∀ b (i : Fin 2), 0 ≤ z b i ∧ z b i ≤ 1 := by
    intro b i
    cases b <;> refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ Fin.elim0 k) j) i
    · simp [z]
    · simp [z]; norm_num
    · simp [z]
    · simp [z]; norm_num
  rcases exists_mergedCollider_pair_realization (by norm_num : (0 : ℝ) < px)
      (by norm_num : px < 1) hpy0 hpy1 hz with
    ⟨ΩT, mΩT, 𝒰T, m𝒰T, ΩE, mΩE, 𝒰E, m𝒰E, T, E, hm, hTpX, hEpX, hTpY, _, hTz, hEz⟩
  have hpE0 : E.pE 0 = 1 := by
    rw [E.pE_eq_weighted 0, hEpX, hEz true 0, hEz false 0]
    simp [px, z]
  have hpE1 : E.pE 1 = 29 / 50 := by
    rw [E.pE_eq_weighted 1, hEpX, hEz true 1, hEz false 1]
    simp [px, z]; norm_num
  have hpTT : T.pT true = 79 / 100 := by
    rw [T.pT_eq_sum true, Fin.sum_univ_two, hTpY 0, hTpY 1, hTz true 0, hTz true 1]
    simp [py, z]; norm_num
  have hpTF : T.pT false = 58 / 100 := by
    rw [T.pT_eq_sum false, Fin.sum_univ_two, hTpY 0, hTpY 1, hTz false 0, hTz false 1]
    simp [py, z]; norm_num
  have hphi : ∑ i : Fin 2, phiTerm T.pX (T.pY i) (E.pE i) = 3 / 10 := by
    rw [Fin.sum_univ_two, hTpX, hTpY 0, hTpY 1, hpE0, hpE1, phiTerm_def, phiTerm_def]
    simp only [px, py, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have htheta : ∑ i : Fin 2, thetaTerm T.pX (T.pY i) (E.pE i) = 0 := by
    rw [Fin.sum_univ_two, hTpX, hTpY 0, hTpY 1, hpE0, hpE1, thetaTerm_def, thetaTerm_def]
    simp only [px, py, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  refine ⟨ΩT, mΩT, 𝒰T, m𝒰T, ΩE, mΩE, 𝒰E, m𝒰E, T, E, hm, ?_, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    rw [hTpX, hpE0]
    norm_num [px]
  · refine ⟨1, ?_⟩
    rw [hTpX, hpE1]
    norm_num [px]
  · rw [hpTT, hpTF, hphi, htheta]
    norm_num

/-- Counterexample to the literal upper-bound tightening remark following
`thm:experimental-observational-bounds` (`sections/merging-observational-experimental.tex:65`):
on a non-degenerate `Fin 2 × Fin 2` model (`0 < P(Y) < 1`, `0 < P(C) < 1`), even when at every
stratum `c : Fin 2`, `p^E_{10c}` exceeds `max (1 - (p_x + δ^c_X)) (p_x + δ^c_X)` and
`p^E_{11c}` lies strictly in `(min, max)`, the merged upper bound still equals the
`C`-stratified Dawid upper bound `p^T_{11} - \Gamma_C`. -/
theorem counterexample_thm6_tightening_remark :
    let δX : Fin 2 → ℝ := fun _ ↦ 0
    ∃ (ΩT : Type) (_ : MeasurableSpace ΩT) (𝒰T : Fin 4 → Type) (_ : ∀ v, MeasurableSpace (𝒰T v))
      (ΩE : Type) (_ : MeasurableSpace ΩE) (𝒰E : Fin 4 → Type) (_ : ∀ v, MeasurableSpace (𝒰E v))
      (T : TridentSCM 1 1 ΩT 𝒰T) (E : ConfoundedTridentSCM 1 1 ΩE 𝒰E),
      IsMergedTrident T E δX ∧
        (∀ c : Fin 2,
          (∃ i : Fin 2, max (1 - (T.pX + δX c)) (T.pX + δX c) < E.pE i c) ∧
          (∃ j : Fin 2, ¬ (max (1 - (T.pX + δX c)) (T.pX + δX c) < E.pE j c) ∧
            ¬ (E.pE j c < min (1 - (T.pX + δX c)) (T.pX + δX c)))) ∧
        ∑ c : Fin 2, T.pC c *
            min (T.pTC true c - ∑ i : Fin 2, phiTerm (T.pX + δX c) (T.pY i) (E.pE i c))
              ((1 - T.pTC false c) -
                ∑ i : Fin 2, thetaTerm (T.pX + δX c) (T.pY i) (E.pE i c)) =
          T.pT true - dawidUpperDefect T.P T.X T.Z T.C := by
  intro δX
  let px : ℝ := 3 / 5
  let py : Fin 2 → ℝ := ![3 / 10, 7 / 10]
  let pC : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let qx : Fin 2 → ℝ := fun _ ↦ 3 / 5
  let z : Bool → Fin 2 → Fin 2 → ℝ :=
    fun | false => ![fun _ ↦ 1, fun _ ↦ 2 / 5] | true => ![fun _ ↦ 1, fun _ ↦ 7 / 10]
  rcases fin2_dist_of_eq (p := py) rfl (by norm_num) (by norm_num) (by norm_num) with
    ⟨hpy0, hpy1⟩
  rcases fin2_dist_of_eq (p := pC) rfl (by norm_num) (by norm_num) (by norm_num) with
    ⟨hpC0, hpC1⟩
  have hqx : ∀ c : Fin 2, 0 < qx c ∧ qx c < 1 := fun _ ↦ by norm_num [qx]
  have hz : ∀ b (i c : Fin 2), 0 ≤ z b i c ∧ z b i c ≤ 1 := by
    intro b i _
    cases b <;> refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ Fin.elim0 k) j) i
    · simp [z]
    · simp [z]; norm_num
    · simp [z]
    · simp [z]; norm_num
  rcases exists_tridentSCM_realization (by norm_num : (0 : ℝ) < px)
      (by norm_num : px < 1) hpy0 hpy1 hpC0 hpC1 hz true with
    ⟨ΩT, mΩT, 𝒰T, m𝒰T, T, hTpX, hTpY, hTpC, hTz, _⟩
  rcases exists_confoundedTridentSCM_realization hqx hpy0 hpy1 hpC0 hpC1 hz with
    ⟨ΩE, mΩE, 𝒰E, m𝒰E, E, hEpY, hEpC, hEpX, hEz⟩
  have hm : IsMergedTrident T E δX :=
    isMergedTrident_of_realizations hTpX hEpX (fun _ ↦ by simp [qx, px, δX])
      hTpY hEpY hTpC hEpC hTz hEz
  have hpE0 (c : Fin 2) : E.pE 0 c = 1 := by
    rw [E.pE_eq_weighted 0 c, hEpX c, hEz true 0 c, hEz false 0 c]
    simp [qx, z]
  have hpE1 (c : Fin 2) : E.pE 1 c = 29 / 50 := by
    rw [E.pE_eq_weighted 1 c, hEpX c, hEz true 1 c, hEz false 1 c]
    simp [qx, z]; norm_num
  have hpTCT (c : Fin 2) : T.pTC true c = 79 / 100 := by
    rw [T.pTC_eq_sum true c, Fin.sum_univ_two, hTpY 0, hTpY 1, hTz true 0 c, hTz true 1 c]
    simp [py, z]; norm_num
  have hpTCF (c : Fin 2) : T.pTC false c = 58 / 100 := by
    rw [T.pTC_eq_sum false c, Fin.sum_univ_two, hTpY 0, hTpY 1, hTz false 0 c, hTz false 1 c]
    simp [py, z]; norm_num
  have hpTT : T.pT true = 79 / 100 := by
    rw [T.pT_eq_sum_C true, Fin.sum_univ_two, hTpC 0, hTpC 1, hpTCT 0, hpTCT 1]
    simp [pC]; norm_num
  have hdawid : dawidUpperDefect T.P T.X T.Z T.C = 37 / 100 := by
    rw [trident_dawidUpperDefect_eq, Fin.sum_univ_two, hTpC 0, hTpC 1,
      hpTCT 0, hpTCT 1, hpTCF 0, hpTCF 1]
    simp [pC]; norm_num
  have hphi (c : Fin 2) :
      ∑ i : Fin 2, phiTerm (T.pX + δX c) (T.pY i) (E.pE i c) = 3 / 10 := by
    rw [Fin.sum_univ_two, hTpX, hTpY 0, hTpY 1, hpE0 c, hpE1 c, phiTerm_def, phiTerm_def]
    simp only [px, py, δX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have htheta (c : Fin 2) :
      ∑ i : Fin 2, thetaTerm (T.pX + δX c) (T.pY i) (E.pE i c) = 0 := by
    rw [Fin.sum_univ_two, hTpX, hTpY 0, hTpY 1, hpE0 c, hpE1 c, thetaTerm_def, thetaTerm_def]
    simp only [px, py, δX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  refine ⟨ΩT, mΩT, 𝒰T, m𝒰T, ΩE, mΩE, 𝒰E, m𝒰E, T, E, hm, ?_, ?_⟩
  · intro c
    refine ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩
    · rw [hTpX, hpE0 c]
      norm_num [px, δX]
    · rw [hTpX, hpE1 c]
      norm_num [px, δX]
  · rw [Fin.sum_univ_two, hTpC 0, hTpC 1, hpTCT 0, hpTCT 1, hpTCF 0, hpTCF 1,
      hphi 0, hphi 1, htheta 0, htheta 1, hpTT, hdawid]
    simp [pC]; norm_num

/-- Counterexample to the literal strict-tightening characterization in Lemma 5
(`lem:joint-bound-tightening-conditions`, `sections/merging-observational-experimental.tex:34`):
on a non-degenerate `Fin 2 × Fin 2` model (`0 < P(Y) < 1`, `0 < P(C) < 1`), within every stratum
`c : Fin 2`, `zCond true i c > zCond false i c` and `zCond true i c > 1 - zCond false i c` both
hold at `i = 0` and fail at `i = 1` (where equality holds), yet both Theorem 4 bounds collapse
to the `C`-stratified Dawid Eq. (2) bounds. -/
theorem counterexample_lemma5_literal_tightening :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (𝒰 : Fin 4 → Type) (_ : ∀ v, MeasurableSpace (𝒰 v))
      (T : TridentSCM 1 1 Ω 𝒰),
      (∀ c : Fin 2,
        (∃ i : Fin 2, T.zCond false i c < T.zCond true i c) ∧
        (∃ j : Fin 2, ¬ (T.zCond false j c < T.zCond true j c)) ∧
        (∃ i : Fin 2, 1 - T.zCond false i c < T.zCond true i c) ∧
        (∃ j : Fin 2, ¬ (1 - T.zCond false j c < T.zCond true j c))) ∧
      (∑ c : Fin 2, T.pC c * deltaOfCond 1 T.pY (fun b i ↦ T.zCond b i c) =
        dawidLowerBound T.P T.X T.Z T.C) ∧
      (T.pT true - ∑ c : Fin 2, T.pC c * gammaOfCond 1 T.pY (fun b i ↦ T.zCond b i c) =
        T.pT true - dawidUpperDefect T.P T.X T.Z T.C) := by
  let px : ℝ := 1 / 2
  let py : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let pC : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let z : Bool → Fin 2 → Fin 2 → ℝ :=
    fun | false => ![fun _ ↦ 1 / 2, fun _ ↦ 1 / 2] | true => ![fun _ ↦ 4 / 5, fun _ ↦ 1 / 2]
  rcases fin2_dist_of_eq (p := py) rfl (by norm_num) (by norm_num) (by norm_num) with
    ⟨hpy0, hpy1⟩
  rcases fin2_dist_of_eq (p := pC) rfl (by norm_num) (by norm_num) (by norm_num) with
    ⟨hpC0, hpC1⟩
  have hz : ∀ b (i c : Fin 2), 0 ≤ z b i c ∧ z b i c ≤ 1 := by
    intro b i _
    cases b <;> refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ Fin.elim0 k) j) i <;>
      · simp [z]; norm_num
  rcases exists_tridentSCM_realization (by norm_num : (0 : ℝ) < px)
      (by norm_num : px < 1) hpy0 hpy1 hpC0 hpC1 hz true with
    ⟨Ω, mΩ, 𝒰, m𝒰, T, _, hTpY, hTpC, hTz, _⟩
  have hpTCT (c : Fin 2) : T.pTC true c = 13 / 20 := by
    rw [T.pTC_eq_sum true c, Fin.sum_univ_two, hTpY 0, hTpY 1, hTz true 0 c, hTz true 1 c]
    simp [py, z]; norm_num
  have hpTCF (c : Fin 2) : T.pTC false c = 1 / 2 := by
    rw [T.pTC_eq_sum false c, Fin.sum_univ_two, hTpY 0, hTpY 1, hTz false 0 c, hTz false 1 c]
    simp [py, z]; norm_num
  have hdel (c : Fin 2) : deltaOfCond 1 T.pY (fun b i ↦ T.zCond b i c) = 3 / 20 := by
    rw [deltaOfCond_def, Fin.sum_univ_two, hTpY 0, hTpY 1, hTz true 0 c, hTz false 0 c,
      hTz true 1 c, hTz false 1 c]
    simp [py, z]; norm_num
  have hgam (c : Fin 2) : gammaOfCond 1 T.pY (fun b i ↦ T.zCond b i c) = 3 / 20 := by
    rw [gammaOfCond_def, Fin.sum_univ_two, hTpY 0, hTpY 1, hTz true 0 c, hTz false 0 c,
      hTz true 1 c, hTz false 1 c]
    simp [py, z]; norm_num
  refine ⟨Ω, mΩ, 𝒰, m𝒰, T, ?_, ?_, ?_⟩
  · intro c
    refine ⟨⟨0, ?_⟩, ⟨1, ?_⟩, ⟨0, ?_⟩, ⟨1, ?_⟩⟩
    · rw [hTz false 0 c, hTz true 0 c]; simp [z]; norm_num
    · rw [hTz false 1 c, hTz true 1 c]; simp [z]
    · rw [hTz false 0 c, hTz true 0 c]; simp [z]; norm_num
    · rw [hTz false 1 c, hTz true 1 c]; simp [z]; norm_num
  · rw [trident_dawidLowerBound_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      hTpC 0, hTpC 1, hdel 0, hdel 1, hpTCT 0, hpTCT 1, hpTCF 0, hpTCF 1]
    simp [pC]; norm_num
  · rw [trident_dawidUpperDefect_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      hTpC 0, hTpC 1, hgam 0, hgam 1, hpTCT 0, hpTCT 1, hpTCF 0, hpTCF 1]
    simp [pC]; norm_num

/-- Counterexample to the literal lower-bound display in `thm:experimental-observational-bounds`
(`sections/merging-observational-experimental.tex:57-58`), which writes
$P^T(Z = 0 \mid X = 1, C)$ in place of $P^T(Z = 1 \mid X = 0, C)$: on a non-degenerate
`Fin 2 × Fin 2` constant-outcome model (`p_y = p_C = (1 / 2, 1 / 2)`, `z = 4 / 5`, `T.pns = 0`),
the literal display evaluates to `3 / 5 > T.pns`. -/
theorem counterexample_thm6_lower_bound_typo :
    ∃ (ΩT : Type) (_ : MeasurableSpace ΩT) (𝒰T : Fin 4 → Type) (_ : ∀ v, MeasurableSpace (𝒰T v))
      (ΩE : Type) (_ : MeasurableSpace ΩE) (𝒰E : Fin 4 → Type) (_ : ∀ v, MeasurableSpace (𝒰E v))
      (T : TridentSCM 1 1 ΩT 𝒰T) (E : ConfoundedTridentSCM 1 1 ΩE 𝒰E),
      IsMergedTrident T E (fun _ ↦ 0) ∧
        T.pns < ∑ c : Fin 2, T.pC c * max 0
          ((T.P[|{ω | T.X ω = true ∧ T.C ω = c}]).real {ω | T.Z ω = true} -
            (T.P[|{ω | T.X ω = true ∧ T.C ω = c}]).real {ω | T.Z ω = false}) := by
  let px : ℝ := 1 / 2
  let py : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let pC : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let qx : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let z : Bool → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 4 / 5
  have hpy0 : ∀ i : Fin 2, 0 < py i :=
    Fin.forall_fin_two.mpr ⟨by simp [py], by simp [py]⟩
  have hpy1 : ∑ i : Fin 2, py i = 1 := by
    rw [Fin.sum_univ_two]; simp [py]; norm_num
  have hpC0 : ∀ c : Fin 2, 0 < pC c :=
    Fin.forall_fin_two.mpr ⟨by simp [pC], by simp [pC]⟩
  have hpC1 : ∑ c : Fin 2, pC c = 1 := by
    rw [Fin.sum_univ_two]; simp [pC]; norm_num
  have hqx : ∀ c : Fin 2, 0 < qx c ∧ qx c < 1 := fun _ ↦ by norm_num [qx]
  have hz : ∀ b (i c : Fin 2), 0 ≤ z b i c ∧ z b i c ≤ 1 := fun _ _ _ ↦ by norm_num [z]
  rcases exists_tridentSCM_realization (by norm_num : (0 : ℝ) < px)
      (by norm_num : px < 1) hpy0 hpy1 hpC0 hpC1 hz true with
    ⟨ΩT, mΩT, 𝒰T, m𝒰T, T, hTpX, hTpY, hTpC, hTz, hTpns⟩
  rcases exists_confoundedTridentSCM_realization hqx hpy0 hpy1 hpC0 hpC1 hz with
    ⟨ΩE, mΩE, 𝒰E, m𝒰E, E, hEpY, hEpC, hEpX, hEz⟩
  have hm : IsMergedTrident T E (fun _ ↦ 0) :=
    isMergedTrident_of_realizations hTpX hEpX (fun _ ↦ by simp [qx, px])
      hTpY hEpY hTpC hEpC hTz hEz
  have hpns0 : T.pns = 0 := by
    simp only [↓reduceIte] at hTpns
    rw [hTpns, Fin.sum_univ_two]
    simp [deltaOfCond_def, z]
  have hpTC (c : Fin 2) : T.pTC true c = 4 / 5 := by
    rw [T.pTC_eq_sum true c, Fin.sum_univ_two, hTpY 0, hTpY 1, hTz true 0 c, hTz true 1 c]
    simp [py, z]; norm_num
  have hfalse (c : Fin 2) :
      (T.P[|{ω | T.X ω = true ∧ T.C ω = c}]).real {ω | T.Z ω = false} =
        1 - T.pTC true c := by
    have := T.prob
    have : IsProbabilityMeasure (T.P[|{ω | T.X ω = true ∧ T.C ω = c}]) :=
      cond_isProbabilityMeasure (T.pos_inter_X_C true c)
    rw [T.pTC_def true c]
    exact prob_real_false_eq_one_sub _ T.measurable_Z
  refine ⟨ΩT, mΩT, 𝒰T, m𝒰T, ΩE, mΩE, 𝒰E, m𝒰E, T, E, hm, ?_⟩
  rw [Fin.sum_univ_two, hTpC 0, hTpC 1, ← T.pTC_def true 0, ← T.pTC_def true 1,
    hfalse 0, hfalse 1, hpTC 0, hpTC 1, hpns0]
  simp [pC]; norm_num

/-- Counterexample to the literal universal claim in Appendix Remark 29
(`Appendix/appendix_main.tex:506-508`): even on non-degenerate `ColliderSCM 1` pairs whose cell
probabilities all lie strictly in `(0, 1)`, individual bounds `FreeParamIndivBounds` on
`z' true 1` can force `max 0 (z' true 0 - z' false 0)` to stay strictly positive for every
compatible `z'` (first witness) or to vanish identically for every compatible `z'` (second
witness). -/
theorem counterexample_appendix_remark29 :
    (∃ (ΩT : Type) (_ : MeasurableSpace ΩT) (𝒰T : Fin 3 → Type)
        (_ : ∀ v, MeasurableSpace (𝒰T v))
      (ΩE : Type) (_ : MeasurableSpace ΩE) (𝒰E : Fin 3 → Type)
        (_ : ∀ v, MeasurableSpace (𝒰E v))
      (T : ColliderSCM 1 ΩT 𝒰T) (E : ColliderSCM 1 ΩE 𝒰E),
      IsMergedCollider T E 0 ∧
        (∀ b i, 0 < T.zCond b i ∧ T.zCond b i < 1) ∧
        ∀ z' : Bool → Fin 2 → ℝ,
          IsCompatibleCond 1 T.pX T.pY (T.pT false) (T.pT true) E.pE z' →
            0 < max 0 (z' true 0 - z' false 0)) ∧
    (∃ (ΩT : Type) (_ : MeasurableSpace ΩT) (𝒰T : Fin 3 → Type)
        (_ : ∀ v, MeasurableSpace (𝒰T v))
      (ΩE : Type) (_ : MeasurableSpace ΩE) (𝒰E : Fin 3 → Type)
        (_ : ∀ v, MeasurableSpace (𝒰E v))
      (T : ColliderSCM 1 ΩT 𝒰T) (E : ColliderSCM 1 ΩE 𝒰E),
      IsMergedCollider T E 0 ∧
        (∀ b i, 0 < T.zCond b i ∧ T.zCond b i < 1) ∧
        ∀ z' : Bool → Fin 2 → ℝ,
          IsCompatibleCond 1 T.pX T.pY (T.pT false) (T.pT true) E.pE z' →
            max 0 (z' true 0 - z' false 0) = 0) := by
  constructor
  · let px : ℝ := 1 / 2
    let py : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let z : Bool → Fin 2 → ℝ :=
      fun | false => ![1 / 10, 1 / 50] | true => ![4 / 5, 1 / 50]
    have hpy0 : ∀ i : Fin 2, 0 < py i :=
      Fin.forall_fin_two.mpr ⟨by simp [py], by simp [py]⟩
    have hpy1 : ∑ i : Fin 2, py i = 1 := by
      rw [Fin.sum_univ_two]; simp [py]; norm_num
    have hz_open : ∀ b (i : Fin 2), 0 < z b i ∧ z b i < 1 := by
      intro b i
      cases b <;> refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ Fin.elim0 k) j) i <;>
        · simp [z]; norm_num
    have hz : ∀ b (i : Fin 2), 0 ≤ z b i ∧ z b i ≤ 1 := fun b i ↦
      ⟨(hz_open b i).1.le, (hz_open b i).2.le⟩
    rcases exists_mergedCollider_pair_realization (by norm_num : (0 : ℝ) < px)
        (by norm_num : px < 1) hpy0 hpy1 hz with
      ⟨ΩT, mΩT, 𝒰T, m𝒰T, ΩE, mΩE, 𝒰E, m𝒰E, T, E, hm, hTpX, hEpX, hTpY, _, hTz, hEz⟩
    have hpE0 : E.pE 0 = 9 / 20 := by
      rw [E.pE_eq_weighted 0, hEpX, hEz true 0, hEz false 0]
      simp [px, z]; norm_num
    have hpE1 : E.pE 1 = 1 / 50 := by
      rw [E.pE_eq_weighted 1, hEpX, hEz true 1, hEz false 1]
      simp [px, z]; norm_num
    have hpTT : T.pT true = 41 / 100 := by
      rw [T.pT_eq_sum true, Fin.sum_univ_two, hTpY 0, hTpY 1, hTz true 0, hTz true 1]
      simp [py, z]; norm_num
    refine ⟨ΩT, mΩT, 𝒰T, m𝒰T, ΩE, mΩE, 𝒰E, m𝒰E, T, E, hm, ?_, ?_⟩
    · intro b i; rw [hTz b i]; exact hz_open b i
    · intro z' hz'
      rcases T.standing_bounds with ⟨⟨hTpx0, hTpx1⟩, hTpy, -, -⟩
      have hv := freeParamValid_of_isCompatibleCond hTpx0 hTpx1 (hTpy 0) hz'
      rw [freeParamValid_iff] at hv
      have hind := hv.2 0
      rw [freeParamIndivBounds_iff] at hind
      have hcap : E.pE 1 / T.pX = 1 / 25 := by rw [hpE1, hTpX]; norm_num [px]
      have hz1_le : z' true 1 ≤ 1 / 25 := by
        have hle : z' true 1 ≤ E.pE 1 / T.pX := hind.2.trans (min_le_right _ _)
        rwa [hcap] at hle
      have hcompat := compatibility_identity hz'
      have hmarg :=
        ((isCompatibleCond_iff 1 T.pX T.pY (T.pT false) (T.pT true) E.pE z').mp hz').2
      have hrref := (marginal_system_iff_isRrefSolution
        (sub_pos.mpr hTpx1).ne' (hTpy 0).ne' hcompat z').mp hmarg
      have hdelta := delta_y0_eq_freeParam (sub_pos.mpr hTpx1).ne' (hTpy 0).ne' hrref
      have hpos : 0 < z' true 0 - z' false 0 := by
        rw [hdelta, Fin.sum_univ_one]
        refine div_pos ?_ (mul_pos (sub_pos.mpr hTpx1) (hTpy 0))
        have hpy0_val : py 0 = 1 / 2 := by simp [py]
        have hpy1_val : py 1 = 1 / 2 := by simp [py]
        change 0 < T.pT true - E.pE 0 * T.pY 0 - T.pY 1 * z' true 1
        rw [hpTT, hpE0, hTpY 0, hTpY 1, hpy0_val, hpy1_val]
        linarith
      exact lt_of_lt_of_le hpos (le_max_right _ _)
  · let px : ℝ := 1 / 2
    let py : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let z : Bool → Fin 2 → ℝ :=
      fun | false => ![4 / 5, 49 / 50] | true => ![1 / 10, 49 / 50]
    have hpy0 : ∀ i : Fin 2, 0 < py i :=
      Fin.forall_fin_two.mpr ⟨by simp [py], by simp [py]⟩
    have hpy1 : ∑ i : Fin 2, py i = 1 := by
      rw [Fin.sum_univ_two]; simp [py]; norm_num
    have hz_open : ∀ b (i : Fin 2), 0 < z b i ∧ z b i < 1 := by
      intro b i
      cases b <;> refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ Fin.elim0 k) j) i <;>
        · simp [z]; norm_num
    have hz : ∀ b (i : Fin 2), 0 ≤ z b i ∧ z b i ≤ 1 := fun b i ↦
      ⟨(hz_open b i).1.le, (hz_open b i).2.le⟩
    rcases exists_mergedCollider_pair_realization (by norm_num : (0 : ℝ) < px)
        (by norm_num : px < 1) hpy0 hpy1 hz with
      ⟨ΩT, mΩT, 𝒰T, m𝒰T, ΩE, mΩE, 𝒰E, m𝒰E, T, E, hm, hTpX, hEpX, hTpY, _, hTz, hEz⟩
    have hpE0 : E.pE 0 = 9 / 20 := by
      rw [E.pE_eq_weighted 0, hEpX, hEz true 0, hEz false 0]
      simp [px, z]; norm_num
    have hpE1 : E.pE 1 = 49 / 50 := by
      rw [E.pE_eq_weighted 1, hEpX, hEz true 1, hEz false 1]
      simp [px, z]; norm_num
    have hpTT : T.pT true = 27 / 50 := by
      rw [T.pT_eq_sum true, Fin.sum_univ_two, hTpY 0, hTpY 1, hTz true 0, hTz true 1]
      simp [py, z]; norm_num
    refine ⟨ΩT, mΩT, 𝒰T, m𝒰T, ΩE, mΩE, 𝒰E, m𝒰E, T, E, hm, ?_, ?_⟩
    · intro b i; rw [hTz b i]; exact hz_open b i
    · intro z' hz'
      rcases T.standing_bounds with ⟨⟨hTpx0, hTpx1⟩, hTpy, -, -⟩
      have hv := freeParamValid_of_isCompatibleCond hTpx0 hTpx1 (hTpy 0) hz'
      rw [freeParamValid_iff] at hv
      have hind := hv.2 0
      rw [freeParamIndivBounds_iff] at hind
      have hlow : (E.pE 1 - (1 - T.pX)) / T.pX = 24 / 25 := by
        rw [hpE1, hTpX]; norm_num [px]
      have hz1_ge : 24 / 25 ≤ z' true 1 := by
        have hge : (E.pE 1 - (1 - T.pX)) / T.pX ≤ z' true 1 :=
          (le_max_right _ _).trans hind.1
        rwa [hlow] at hge
      have hcompat := compatibility_identity hz'
      have hmarg :=
        ((isCompatibleCond_iff 1 T.pX T.pY (T.pT false) (T.pT true) E.pE z').mp hz').2
      have hrref := (marginal_system_iff_isRrefSolution
        (sub_pos.mpr hTpx1).ne' (hTpy 0).ne' hcompat z').mp hmarg
      have hdelta := delta_y0_eq_freeParam (sub_pos.mpr hTpx1).ne' (hTpy 0).ne' hrref
      have hle : z' true 0 - z' false 0 ≤ 0 := by
        rw [hdelta, Fin.sum_univ_one]
        refine div_nonpos_of_nonpos_of_nonneg ?_
          (mul_pos (sub_pos.mpr hTpx1) (hTpy 0)).le
        have hpy0_val : py 0 = 1 / 2 := by simp [py]
        have hpy1_val : py 1 = 1 / 2 := by simp [py]
        change T.pT true - E.pE 0 * T.pY 0 - T.pY 1 * z' true 1 ≤ 0
        rw [hpTT, hpE0, hTpY 0, hTpY 1, hpy0_val, hpy1_val]
        linarith
      exact max_eq_left hle

/-- Counterexample to the literal universal claim in Appendix Remark 32
(`Appendix/appendix_main.tex:544-546`): even on non-degenerate `ColliderSCM 1` pairs whose cell
probabilities all lie strictly in `(0, 1)`, sum feasibility bounds `FreeParamSumBounds` can force
`max 0 (z' true 1 - z' false 1)` to stay strictly positive for every compatible `z'` (first
witness) or to vanish identically for every compatible `z'` (second witness). -/
theorem counterexample_appendix_remark32 :
    (∃ (ΩT : Type) (_ : MeasurableSpace ΩT) (𝒰T : Fin 3 → Type)
        (_ : ∀ v, MeasurableSpace (𝒰T v))
      (ΩE : Type) (_ : MeasurableSpace ΩE) (𝒰E : Fin 3 → Type)
        (_ : ∀ v, MeasurableSpace (𝒰E v))
      (T : ColliderSCM 1 ΩT 𝒰T) (E : ColliderSCM 1 ΩE 𝒰E),
      IsMergedCollider T E 0 ∧
        (∀ b i, 0 < T.zCond b i ∧ T.zCond b i < 1) ∧
        ∀ z' : Bool → Fin 2 → ℝ,
          IsCompatibleCond 1 T.pX T.pY (T.pT false) (T.pT true) E.pE z' →
            0 < max 0 (z' true 1 - z' false 1)) ∧
    (∃ (ΩT : Type) (_ : MeasurableSpace ΩT) (𝒰T : Fin 3 → Type)
        (_ : ∀ v, MeasurableSpace (𝒰T v))
      (ΩE : Type) (_ : MeasurableSpace ΩE) (𝒰E : Fin 3 → Type)
        (_ : ∀ v, MeasurableSpace (𝒰E v))
      (T : ColliderSCM 1 ΩT 𝒰T) (E : ColliderSCM 1 ΩE 𝒰E),
      IsMergedCollider T E 0 ∧
        (∀ b i, 0 < T.zCond b i ∧ T.zCond b i < 1) ∧
        ∀ z' : Bool → Fin 2 → ℝ,
          IsCompatibleCond 1 T.pX T.pY (T.pT false) (T.pT true) E.pE z' →
            max 0 (z' true 1 - z' false 1) = 0) := by
  constructor
  · let px : ℝ := 1 / 2
    let py : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let z : Bool → Fin 2 → ℝ :=
      fun | false => ![4 / 5, 5 / 8] | true => ![9 / 10, 7 / 8]
    rcases fin2_dist_of_eq (p := py) rfl (by norm_num) (by norm_num) (by norm_num) with
      ⟨hpy0, hpy1⟩
    have hz_open := bool_fin2_mem_Ioo (z := z) rfl rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hz : ∀ b (i : Fin 2), 0 ≤ z b i ∧ z b i ≤ 1 := fun b i ↦
      ⟨(hz_open b i).1.le, (hz_open b i).2.le⟩
    rcases exists_mergedCollider_pair_realization (by norm_num : (0 : ℝ) < px)
        (by norm_num : px < 1) hpy0 hpy1 hz with
      ⟨ΩT, mΩT, 𝒰T, m𝒰T, ΩE, mΩE, 𝒰E, m𝒰E, T, E, hm, hTpX, hEpX, hTpY, _, hTz, hEz⟩
    have hpE1 : E.pE 1 = 3 / 4 := by
      rw [E.pE_eq_weighted 1, hEpX, hEz true 1, hEz false 1]
      simp [px, z]; norm_num
    have hpTT : T.pT true = 71 / 80 := by
      rw [T.pT_eq_sum true, Fin.sum_univ_two, hTpY 0, hTpY 1, hTz true 0, hTz true 1]
      simp [py, z]; norm_num
    refine ⟨ΩT, mΩT, 𝒰T, m𝒰T, ΩE, mΩE, 𝒰E, m𝒰E, T, E, hm, ?_, ?_⟩
    · intro b i; rw [hTz b i]; exact hz_open b i
    · intro z' hz'
      rcases T.standing_bounds with ⟨⟨hTpx0, hTpx1⟩, hTpy, -, -⟩
      have hv := freeParamValid_of_isCompatibleCond hTpx0 hTpx1 (hTpy 0) hz'
      rw [freeParamValid_iff, freeParamSumBounds_iff] at hv
      have hsum_ge : T.pT true - T.pY 0 ≤ T.pY 1 * z' true 1 := by
        have hle := (le_max_right _ _).trans hv.1.1
        rw [Fin.sum_univ_one] at hle
        exact hle
      have hpy0_val : py 0 = 1 / 2 := by simp [py]
      have hpy1_val : py 1 = 1 / 2 := by simp [py]
      rw [hpTT, hTpY 0, hTpY 1, hpy0_val, hpy1_val] at hsum_ge
      have hz1_ge : 31 / 40 ≤ z' true 1 := by linarith
      have hcompat := compatibility_identity hz'
      have hmarg :=
        ((isCompatibleCond_iff 1 T.pX T.pY (T.pT false) (T.pT true) E.pE z').mp hz').2
      have hrref := (marginal_system_iff_isRrefSolution
        (sub_pos.mpr hTpx1).ne' (hTpy 0).ne' hcompat z').mp hmarg
      have hdelta := delta_succ_eq_freeParam (sub_pos.mpr hTpx1).ne' hrref 0
      change z' true 1 - z' false 1 = (z' true 1 - E.pE 1) / (1 - T.pX) at hdelta
      have hpos : 0 < z' true 1 - z' false 1 := by
        rw [hdelta, hpE1, hTpX]
        exact div_pos (by linarith) (by norm_num [px])
      exact lt_of_lt_of_le hpos (le_max_right _ _)
  · let px : ℝ := 1 / 2
    let py : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let z : Bool → Fin 2 → ℝ :=
      fun | false => ![1 / 5, 3 / 8] | true => ![1 / 10, 1 / 8]
    rcases fin2_dist_of_eq (p := py) rfl (by norm_num) (by norm_num) (by norm_num) with
      ⟨hpy0, hpy1⟩
    have hz_open := bool_fin2_mem_Ioo (z := z) rfl rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hz : ∀ b (i : Fin 2), 0 ≤ z b i ∧ z b i ≤ 1 := fun b i ↦
      ⟨(hz_open b i).1.le, (hz_open b i).2.le⟩
    rcases exists_mergedCollider_pair_realization (by norm_num : (0 : ℝ) < px)
        (by norm_num : px < 1) hpy0 hpy1 hz with
      ⟨ΩT, mΩT, 𝒰T, m𝒰T, ΩE, mΩE, 𝒰E, m𝒰E, T, E, hm, hTpX, hEpX, hTpY, _, hTz, hEz⟩
    have hpE1 : E.pE 1 = 1 / 4 := by
      rw [E.pE_eq_weighted 1, hEpX, hEz true 1, hEz false 1]
      simp [px, z]; norm_num
    have hpTT : T.pT true = 9 / 80 := by
      rw [T.pT_eq_sum true, Fin.sum_univ_two, hTpY 0, hTpY 1, hTz true 0, hTz true 1]
      simp [py, z]; norm_num
    refine ⟨ΩT, mΩT, 𝒰T, m𝒰T, ΩE, mΩE, 𝒰E, m𝒰E, T, E, hm, ?_, ?_⟩
    · intro b i; rw [hTz b i]; exact hz_open b i
    · intro z' hz'
      rcases T.standing_bounds with ⟨⟨hTpx0, hTpx1⟩, hTpy, -, -⟩
      have hv := freeParamValid_of_isCompatibleCond hTpx0 hTpx1 (hTpy 0) hz'
      rw [freeParamValid_iff, freeParamSumBounds_iff] at hv
      have hsum_le : T.pY 1 * z' true 1 ≤ T.pT true := by
        have hle := hv.1.2.trans (min_le_right _ _)
        rw [Fin.sum_univ_one] at hle
        exact hle
      have hpy1_val : py 1 = 1 / 2 := by simp [py]
      rw [hpTT, hTpY 1, hpy1_val] at hsum_le
      have hz1_le : z' true 1 ≤ 9 / 40 := by linarith
      have hcompat := compatibility_identity hz'
      have hmarg :=
        ((isCompatibleCond_iff 1 T.pX T.pY (T.pT false) (T.pT true) E.pE z').mp hz').2
      have hrref := (marginal_system_iff_isRrefSolution
        (sub_pos.mpr hTpx1).ne' (hTpy 0).ne' hcompat z').mp hmarg
      have hdelta := delta_succ_eq_freeParam (sub_pos.mpr hTpx1).ne' hrref 0
      change z' true 1 - z' false 1 = (z' true 1 - E.pE 1) / (1 - T.pX) at hdelta
      have hle : z' true 1 - z' false 1 ≤ 0 := by
        rw [hdelta, hpE1, hTpX]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num [px])
      exact max_eq_left hle

/-- Counterexample to the strict inequality in `lem:pns-all-right-extereme`
(`Appendix/appendix_main.tex:559-576`): on a non-degenerate `Fin 2` model (`p_y = (1 / 2, 1 / 2)`,
`z _ _ = 1`), we have `p^T_{11} = p^T_{10} = 1` and both sides of
`p^T_{00} < p^T_{11} - \sum_i \Phi_i` equal `0`. -/
theorem counterexample_lem_all_right_extreme_strict :
    ∃ (ΩT : Type) (_ : MeasurableSpace ΩT) (𝒰T : Fin 3 → Type) (_ : ∀ v, MeasurableSpace (𝒰T v))
      (ΩE : Type) (_ : MeasurableSpace ΩE) (𝒰E : Fin 3 → Type) (_ : ∀ v, MeasurableSpace (𝒰E v))
      (T : ColliderSCM 1 ΩT 𝒰T) (E : ColliderSCM 1 ΩE 𝒰E),
      IsMergedCollider T E 0 ∧ 1 - T.pX < T.pX ∧ (∀ i : Fin 2, T.pX ≤ E.pE i) ∧
        ¬ (1 - T.pT false < T.pT true - ∑ i : Fin 2, phiTerm T.pX (T.pY i) (E.pE i)) := by
  let px : ℝ := 3 / 4
  let py : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let z : Bool → Fin 2 → ℝ := fun _ _ ↦ 1
  have hpy0 : ∀ i : Fin 2, 0 < py i :=
    Fin.forall_fin_two.mpr ⟨by simp [py], by simp [py]⟩
  have hpy1 : ∑ i : Fin 2, py i = 1 := by
    rw [Fin.sum_univ_two]; simp [py]; norm_num
  have hz : ∀ b (i : Fin 2), 0 ≤ z b i ∧ z b i ≤ 1 := fun _ _ ↦ by norm_num [z]
  rcases exists_mergedCollider_pair_realization (by norm_num : (0 : ℝ) < px)
      (by norm_num : px < 1) hpy0 hpy1 hz with
    ⟨ΩT, mΩT, 𝒰T, m𝒰T, ΩE, mΩE, 𝒰E, m𝒰E, T, E, hm, hTpX, hEpX, hTpY, _, hTz, hEz⟩
  have hpE (i : Fin 2) : E.pE i = 1 := by
    rw [E.pE_eq_weighted i, hEpX, hEz true i, hEz false i]
    norm_num [px, z]
  have hpTT : T.pT true = 1 := by
    rw [T.pT_eq_sum true, Fin.sum_univ_two, hTpY 0, hTpY 1, hTz true 0, hTz true 1]
    simp [py, z]; norm_num
  have hpTF : T.pT false = 1 := by
    rw [T.pT_eq_sum false, Fin.sum_univ_two, hTpY 0, hTpY 1, hTz false 0, hTz false 1]
    simp [py, z]; norm_num
  have hphi : ∑ i : Fin 2, phiTerm T.pX (T.pY i) (E.pE i) = 1 := by
    rw [Fin.sum_univ_two, hTpX, hTpY 0, hTpY 1, hpE 0, hpE 1, phiTerm_def, phiTerm_def]
    simp [px, py]; norm_num
  refine ⟨ΩT, mΩT, 𝒰T, m𝒰T, ΩE, mΩE, 𝒰E, m𝒰E, T, E, hm, ?_, ?_, ?_⟩
  · rw [hTpX]; norm_num [px]
  · intro i; rw [hTpX, hpE i]; norm_num [px]
  · rw [hpTT, hpTF, hphi]; norm_num

/-- Counterexample to the strict inequality in `lem:pns-all-left-extereme`
(`Appendix/appendix_main.tex:578-594`): on a non-degenerate `Fin 2` model (`p_y = (1 / 2, 1 / 2)`,
`z _ _ = 0`), we have `p^T_{11} = p^T_{10} = 0` and both sides of
`p^T_{11} < p^T_{00} - \sum_i \Theta_i` equal `0`. -/
theorem counterexample_lem_all_left_extreme_strict :
    ∃ (ΩT : Type) (_ : MeasurableSpace ΩT) (𝒰T : Fin 3 → Type) (_ : ∀ v, MeasurableSpace (𝒰T v))
      (ΩE : Type) (_ : MeasurableSpace ΩE) (𝒰E : Fin 3 → Type) (_ : ∀ v, MeasurableSpace (𝒰E v))
      (T : ColliderSCM 1 ΩT 𝒰T) (E : ColliderSCM 1 ΩE 𝒰E),
      IsMergedCollider T E 0 ∧ 1 - T.pX < T.pX ∧ (∀ i : Fin 2, E.pE i ≤ 1 - T.pX) ∧
        ¬ (T.pT true < (1 - T.pT false) - ∑ i : Fin 2, thetaTerm T.pX (T.pY i) (E.pE i)) := by
  let px : ℝ := 3 / 4
  let py : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let z : Bool → Fin 2 → ℝ := fun _ _ ↦ 0
  have hpy0 : ∀ i : Fin 2, 0 < py i :=
    Fin.forall_fin_two.mpr ⟨by simp [py], by simp [py]⟩
  have hpy1 : ∑ i : Fin 2, py i = 1 := by
    rw [Fin.sum_univ_two]; simp [py]; norm_num
  have hz : ∀ b (i : Fin 2), 0 ≤ z b i ∧ z b i ≤ 1 := fun _ _ ↦ by norm_num [z]
  rcases exists_mergedCollider_pair_realization (by norm_num : (0 : ℝ) < px)
      (by norm_num : px < 1) hpy0 hpy1 hz with
    ⟨ΩT, mΩT, 𝒰T, m𝒰T, ΩE, mΩE, 𝒰E, m𝒰E, T, E, hm, hTpX, hEpX, hTpY, _, hTz, hEz⟩
  have hpE (i : Fin 2) : E.pE i = 0 := by
    rw [E.pE_eq_weighted i, hEpX, hEz true i, hEz false i]
    norm_num [px, z]
  have hpTT : T.pT true = 0 := by
    rw [T.pT_eq_sum true, Fin.sum_univ_two, hTpY 0, hTpY 1, hTz true 0, hTz true 1]
    simp [z]
  have hpTF : T.pT false = 0 := by
    rw [T.pT_eq_sum false, Fin.sum_univ_two, hTpY 0, hTpY 1, hTz false 0, hTz false 1]
    simp [z]
  have htheta : ∑ i : Fin 2, thetaTerm T.pX (T.pY i) (E.pE i) = 1 := by
    rw [Fin.sum_univ_two, hTpX, hTpY 0, hTpY 1, hpE 0, hpE 1, thetaTerm_def, thetaTerm_def]
    simp [px, py]; norm_num
  refine ⟨ΩT, mΩT, 𝒰T, m𝒰T, ΩE, mΩE, 𝒰E, m𝒰E, T, E, hm, ?_, ?_, ?_⟩
  · rw [hTpX]; norm_num [px]
  · intro i; rw [hTpX, hpE i]; norm_num [px]
  · rw [hpTT, hpTF, htheta]; norm_num

end Counterexamples

end

end Papers.arxiv_2310_08406
