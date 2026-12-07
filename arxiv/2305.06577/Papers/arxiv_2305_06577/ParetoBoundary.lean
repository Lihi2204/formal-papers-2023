module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Byrne, Lawrence Ong, Parastoo
   Sadeghi, Badri N. Vellambi, "Preferential Pliable Index Coding", arXiv:2305.06577 (v2),
   https://arxiv.org/abs/2305.06577v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
public import PaperLib.LinearAlgebra.Matrix.RowEchelon
public import Papers.arxiv_2305_06577.Defs
public import TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce

/-!
# Calculation of the Pareto Boundary (Section III-B and Appendices B, C, D)

This module formalizes Section III-B and Appendices B, C, and D, together with
the Pareto-boundary characterizations of $\ell^*$, $s^*$, and Remark 2 from Section II of
Byrne–Ong–Sadeghi–Vellambi, *Preferential Pliable Index Coding* (`arXiv:2305.06577v2`):

1. **External stability of the Pareto boundary and Lemma 1** (`exists_mem_paretoBoundary_le_of_mem`,
   `exists_mem_paretoBoundary_dominates_of_mem_diff`, `paretoBoundary_eq_of_subset`,
   `PPICODProblem.paretoBoundary_eq_paretoRegion_of_subset`,
   `PPICODProblem.paretoBoundary_eq_genParetoRegion_of_subset`,
   `PPICODProblem.minAchievableLength_eq_sInf_feasibleRegion`,
   `PPICODProblem.minAchievableSatisfaction_eq_sInf_feasibleRegion`): Lemma 1, Appendix C, and
   the $\ell^*$ / $s^*$ Pareto-boundary characterizations.
2. **Method 1: Decoding-centric calculation and Proposition 5** (`PPICODProblem.minCodeLength`,
   `PPICODProblem.minGenCodeLength`, `PPICODProblem.FitsDecodingChoice`,
   `PPICODProblem.card_fitsDecodingChoice`,
   `PPICODProblem.minCodeLength_eq_minRank_fitsDecodingChoice`, `PPICODProblem.method1Region`,
   `PPICODProblem.paretoBoundary_method1Region_eq_paretoRegion`,
   `PPICODProblem.paretoBoundary_genMethod1Region_eq_genParetoRegion`,
   `PPICODProblem.mem_paretoRegion_indexCodingProblem_iff`): Proposition 5, Appendix B, and
   Remark 2(2) optimal index code length.
3. **Method 2: Code-centric calculation, RREF unit-row criterion, and Proposition 6**
   (`PPICODProblem.submatrixComplSideInfo`, `PPICODProblem.submatrixSideInfo`,
   `PPICODProblem.mulVec_eq_submatrixComplSideInfo_add_submatrixSideInfo`,
   `PPICODProblem.canDecodeMessage_iff_exists_unit_row_isReducedRowEchelon`,
   `PPICODProblem.canDecodeMessage_iff_exists_unit_row_rowReduceMatrix`,
   `numNonzeroRows`, `card_isReducedRowEchelon_ne_zero`, `card_isReducedRowEchelon_ne_zero_le`,
   `PPICODProblem.method2Region`,
   `PPICODProblem.paretoBoundary_method2Region_eq_paretoRegion`,
   `exists_method1Region_ne_method2Region`): Proposition 6, Appendix D, the
   $\mathcal{O}(q^{(m+1)^2/4})$ matrix count bound, and $\mathcal{R}_1 \neq \mathcal{R}_2$.

## Main declarations

- `Papers.arxiv_2305_06577.paretoBoundary_eq_of_subset`
- `Papers.arxiv_2305_06577.PPICODProblem.paretoBoundary_eq_paretoRegion_of_subset`
- `Papers.arxiv_2305_06577.PPICODProblem.minAchievableLength_eq_sInf_feasibleRegion`
- `Papers.arxiv_2305_06577.PPICODProblem.minAchievableSatisfaction_eq_sInf_feasibleRegion`
- `Papers.arxiv_2305_06577.PPICODProblem.minCodeLength`
- `Papers.arxiv_2305_06577.PPICODProblem.minCodeLength_eq_minRank_fitsDecodingChoice`
- `Papers.arxiv_2305_06577.PPICODProblem.mem_paretoRegion_indexCodingProblem_iff`
- `Papers.arxiv_2305_06577.PPICODProblem.method1Region`
- `Papers.arxiv_2305_06577.PPICODProblem.paretoBoundary_method1Region_eq_paretoRegion`
- `Papers.arxiv_2305_06577.PPICODProblem.canDecodeMessage_iff_exists_unit_row_rowReduceMatrix`
- `Papers.arxiv_2305_06577.card_isReducedRowEchelon_ne_zero_le`
- `Papers.arxiv_2305_06577.PPICODProblem.method2Region`
- `Papers.arxiv_2305_06577.PPICODProblem.paretoBoundary_method2Region_eq_paretoRegion`
- `Papers.arxiv_2305_06577.exists_method1Region_ne_method2Region`

## Source correspondence

- `PPICOD-ISIT-extended.tex` (`arXiv:2305.06577v2`), Section II
  (lines 275, 280–286), Section III-B, and Appendices B, C, and D.

## Formalization Notes

None in Section III-B or Appendices B–D.
-/

public section

namespace Papers.arxiv_2305_06577

open Finset Function Matrix

/-! ### 1. External Stability of the Pareto Boundary and Lemma 1 (Appendix C) -/

/-- For any subset `R ⊆ ℕ × ℝ` whose second projection `Prod.snd '' R` is finite, every point
`p ∈ R` is componentwise bounded below by some Pareto-optimal point `q ∈ paretoBoundary R`. -/
theorem exists_mem_paretoBoundary_le_of_mem {R : Set (ℕ × ℝ)} (hfin : (Prod.snd '' R).Finite)
    {p : ℕ × ℝ} (hp : p ∈ R) : ∃ q ∈ paretoBoundary R, q ≤ p := by
  classical
  let S : Set (ℕ × ℝ) := {q ∈ R | q ≤ p}
  have hS_sub : S ⊆ (Iic p.1 : Set ℕ) ×ˢ (Prod.snd '' R) := fun q ⟨hqR, hqp⟩ ↦
    ⟨mem_coe.mpr (mem_Iic.mpr hqp.1), ⟨q, hqR, rfl⟩⟩
  have hS_fin : S.Finite := ((finite_toSet (Iic p.1)).prod hfin).subset hS_sub
  let F : Finset (ℕ × ℝ) := hS_fin.toFinset
  have hF_ne : F.Nonempty := ⟨p, hS_fin.mem_toFinset.mpr ⟨hp, le_rfl⟩⟩
  let ℓ₀ : ℕ := (F.image Prod.fst).min' (hF_ne.image Prod.fst)
  have hℓ₀_mem : ℓ₀ ∈ F.image Prod.fst := min'_mem (F.image Prod.fst) (hF_ne.image Prod.fst)
  let F₁ : Finset (ℕ × ℝ) := F.filter fun q ↦ q.1 = ℓ₀
  have hF₁_ne : F₁.Nonempty := by
    obtain ⟨q, hqF, hq1⟩ := mem_image.mp hℓ₀_mem; exact ⟨q, mem_filter.mpr ⟨hqF, hq1⟩⟩
  let s₀ : ℝ := (F₁.image Prod.snd).min' (hF₁_ne.image Prod.snd)
  obtain ⟨q₀, hq₀F₁, hq₀2⟩ := mem_image.mp (min'_mem (F₁.image Prod.snd) (hF₁_ne.image Prod.snd))
  have hq₀F : q₀ ∈ F := (mem_filter.mp hq₀F₁).1; have hq₀1 : q₀.1 = ℓ₀ := (mem_filter.mp hq₀F₁).2
  obtain ⟨hq₀R, hq₀p⟩ := hS_fin.mem_toFinset.mp hq₀F
  refine ⟨q₀, ⟨hq₀R, fun r hrR hdom ↦ ?_⟩, hq₀p⟩
  have hrq₀ : r ≤ q₀ := (dominates_iff_lt.mp hdom).le
  have hrF : r ∈ F := hS_fin.mem_toFinset.mpr ⟨hrR, hrq₀.trans hq₀p⟩
  have hℓ₀_le : ℓ₀ ≤ r.1 := min'_le (F.image Prod.fst) r.1 (mem_image_of_mem Prod.fst hrF)
  have hr1_eq : r.1 = ℓ₀ := le_antisymm (hrq₀.1.trans_eq hq₀1) hℓ₀_le; have hs₀_le : s₀ ≤ r.2 :=
    min'_le (F₁.image Prod.snd) r.2 (mem_image_of_mem Prod.snd (mem_filter.mpr ⟨hrF, hr1_eq⟩))
  rcases hdom.2.2 with hlt1 | hlt2
  exacts [(hlt1.trans_eq hq₀1).not_ge hℓ₀_le, (hlt2.trans_eq hq₀2).not_ge hs₀_le]
/-- **External stability of the Pareto boundary** (Appendix C, line 703): if `Prod.snd '' R` is
finite, every point `p ∈ R \ paretoBoundary R` is dominated by some `q ∈ paretoBoundary R`. -/
theorem exists_mem_paretoBoundary_dominates_of_mem_diff {R : Set (ℕ × ℝ)}
    (hfin : (Prod.snd '' R).Finite) {p : ℕ × ℝ} (hp : p ∈ R \ paretoBoundary R) :
    ∃ q ∈ paretoBoundary R, Dominates q p := by
  obtain ⟨q, hq, hqp⟩ := exists_mem_paretoBoundary_le_of_mem hfin hp.1
  exact ⟨q, hq, dominates_iff_lt.mpr (lt_of_le_of_ne hqp fun h ↦ hp.2 (h ▸ hq))⟩
/-- **Lemma 1** (, line 393; Appendix C ,
lines 701–704): if `Prod.snd '' R` is finite and `paretoBoundary R ⊆ R₁ ⊆ R`, then
`paretoBoundary R₁ = paretoBoundary R` ($\mathcal{R}_1^* = \mathcal{R}^*$). -/
theorem paretoBoundary_eq_of_subset {R R₁ : Set (ℕ × ℝ)} (hfin : (Prod.snd '' R).Finite)
    (hstar : paretoBoundary R ⊆ R₁) (hsub : R₁ ⊆ R) : paretoBoundary R₁ = paretoBoundary R := by
  ext p; refine ⟨fun hp ↦ by_contra fun hnot ↦ ?_, fun hp ↦ ⟨hstar hp, fun q hq ↦ hp.2 q (hsub hq)⟩⟩
  obtain ⟨q, hq, hdom⟩ := exists_mem_paretoBoundary_dominates_of_mem_diff hfin ⟨hsub hp.1, hnot⟩
  exact hp.2 q (hstar hq) hdom

namespace PPICODProblem
variable {n m : ℕ} (prob : PPICODProblem n m)
/-- The set of satisfaction metrics occurring in `prob.feasibleRegion F` is finite. -/
theorem finite_snd_feasibleRegion (F : Type*) [Semiring F] :
    (Prod.snd '' prob.feasibleRegion F).Finite := by
  refine (finite_toSet prob.achievableSatisfactionFinset).subset ?_
  rintro _ ⟨_, hp, rfl⟩; exact prob.snd_mem_achievableSatisfactionFinset_of_mem_feasibleRegion hp
/-- The set of satisfaction metrics occurring in `prob.genFeasibleRegion F` is finite. -/
theorem finite_snd_genFeasibleRegion (F : Type*) :
    (Prod.snd '' prob.genFeasibleRegion F).Finite := by
  refine (finite_toSet prob.achievableSatisfactionFinset).subset ?_
  rintro _ ⟨_, hp, rfl⟩; exact prob.snd_mem_achievableSatisfactionFinset_of_mem_genFeasibleRegion hp
/-- **Lemma 1 for the PPICOD feasible region $\mathcal{R}$** (,
line 393): if $\mathcal{R}^* \subseteq \mathcal{R}_1 \subseteq \mathcal{R}$, then
$\mathcal{R}_1^* = \mathcal{R}^*$. -/
theorem paretoBoundary_eq_paretoRegion_of_subset (F : Type*) [Semiring F] {R₁ : Set (ℕ × ℝ)}
    (hstar : prob.paretoRegion F ⊆ R₁) (hsub : R₁ ⊆ prob.feasibleRegion F) :
    paretoBoundary R₁ = prob.paretoRegion F :=
  paretoBoundary_eq_of_subset (prob.finite_snd_feasibleRegion F) hstar hsub
/-- **Lemma 1 for the general PPICOD feasible region $\mathcal{R}_{\mathrm{gen}}$** (line 428): if
$\mathcal{R}_{\mathrm{gen}}^* \subseteq \mathcal{R}_1 \subseteq \mathcal{R}_{\mathrm{gen}}$, then
$\mathcal{R}_1^* = \mathcal{R}_{\mathrm{gen}}^*$. -/
theorem paretoBoundary_eq_genParetoRegion_of_subset (F : Type*) {R₁ : Set (ℕ × ℝ)}
    (hstar : prob.genParetoRegion F ⊆ R₁) (hsub : R₁ ⊆ prob.genFeasibleRegion F) :
    paretoBoundary R₁ = prob.genParetoRegion F :=
  paretoBoundary_eq_of_subset (prob.finite_snd_genFeasibleRegion F) hstar hsub

/-- **Minimum achievable code length $\ell^*$** (Section II line 275 and Remark 2(1) line 283):
the minimum code length over $\mathcal{R}^*$ coincides with the minimum achievable linear code
length over the entire feasible region $\mathcal{R}$. -/
theorem minAchievableLength_eq_sInf_feasibleRegion (F : Type*) [Semiring F] :
    prob.minAchievableLength F = sInf (Prod.fst '' prob.feasibleRegion F) := by
  obtain ⟨D, hD⟩ := prob.exists_isValidDecodingChoice
  have hneR : (Prod.fst '' prob.feasibleRegion F).Nonempty :=
    ⟨m, (m, prob.satisfactionMetric D),
      ⟨⟨1, D, hD, fun i y _ ↦ y (D i), fun _ _ ↦ by simp⟩, rfl⟩, rfl⟩
  obtain ⟨⟨ℓ₀, s₀⟩, hp₀, hℓ₀⟩ := Nat.sInf_mem hneR
  dsimp only at hℓ₀
  obtain ⟨q, hqP, hqp⟩ := exists_mem_paretoBoundary_le_of_mem (prob.finite_snd_feasibleRegion F) hp₀
  have hq_le : q.1 ≤ sInf (Prod.fst '' prob.feasibleRegion F) := hℓ₀ ▸ hqp.1
  have hle_q : sInf (Prod.fst '' prob.feasibleRegion F) ≤ q.1 :=
    Nat.sInf_le ⟨q, hqP.1, rfl⟩
  have hq_eq : q.1 = sInf (Prod.fst '' prob.feasibleRegion F) := le_antisymm hq_le hle_q
  apply le_antisymm
  · exact Nat.sInf_le ⟨q, hqP, hq_eq⟩
  · have hneP : (Prod.fst '' prob.paretoRegion F).Nonempty := ⟨q.1, q, hqP, rfl⟩
    exact le_csInf hneP fun ℓ ⟨p, hp, hp1⟩ ↦ hp1 ▸ Nat.sInf_le ⟨p, hp.1, rfl⟩

/-- **Minimum achievable satisfaction metric $s^*$** (Section II, line 275): the minimum
satisfaction metric over $\mathcal{R}^*$ coincides with the minimum achievable satisfaction metric
over the entire feasible region $\mathcal{R}$. -/
theorem minAchievableSatisfaction_eq_sInf_feasibleRegion (F : Type*) [Semiring F] :
    prob.minAchievableSatisfaction F = sInf (Prod.snd '' prob.feasibleRegion F) := by
  obtain ⟨D, hD⟩ := prob.exists_isValidDecodingChoice
  have hfin : (Prod.snd '' prob.feasibleRegion F).Finite := prob.finite_snd_feasibleRegion F
  have hneR : (Prod.snd '' prob.feasibleRegion F).Nonempty :=
    ⟨prob.satisfactionMetric D, (m, prob.satisfactionMetric D),
      ⟨⟨1, D, hD, fun i y _ ↦ y (D i), fun _ _ ↦ by simp⟩, rfl⟩, rfl⟩
  have hbddR : BddBelow (Prod.snd '' prob.feasibleRegion F) := hfin.bddBelow
  let S : Finset ℝ := hfin.toFinset
  have hSne : S.Nonempty := hfin.toFinset_nonempty.mpr hneR
  let sMin : ℝ := S.min' hSne
  have hsMin_mem : sMin ∈ Prod.snd '' prob.feasibleRegion F :=
    hfin.mem_toFinset.mp (min'_mem S hSne)
  have hsMin_le : ∀ s ∈ Prod.snd '' prob.feasibleRegion F, sMin ≤ s := fun s hs ↦
    min'_le S s (hfin.mem_toFinset.mpr hs)
  have hsInf_eq : sInf (Prod.snd '' prob.feasibleRegion F) = sMin :=
    le_antisymm (csInf_le hbddR hsMin_mem) (le_csInf hneR hsMin_le)
  obtain ⟨⟨ℓ₀, s₀⟩, hp₀, hs₀⟩ := hsMin_mem
  dsimp only at hs₀
  obtain ⟨q, hqP, hqp⟩ := exists_mem_paretoBoundary_le_of_mem hfin hp₀
  have hq_le : q.2 ≤ sMin := hs₀ ▸ hqp.2
  have hle_q : sMin ≤ q.2 := hsMin_le q.2 ⟨q, hqP.1, rfl⟩
  have hq_eq : q.2 = sMin := le_antisymm hq_le hle_q
  have hsub : Prod.snd '' prob.paretoRegion F ⊆ Prod.snd '' prob.feasibleRegion F :=
    Set.image_mono (paretoBoundary_subset _)
  have hneP : (Prod.snd '' prob.paretoRegion F).Nonempty := ⟨q.2, q, hqP, rfl⟩
  rw [hsInf_eq]
  apply le_antisymm
  · exact csInf_le (hbddR.mono hsub) ⟨q, hqP, hq_eq⟩
  · exact le_csInf hneP fun s hs ↦ hsMin_le s (hsub hs)

/-! ### 2. Method 1: Decoding-Centric Calculation, Minrank, and Proposition 5 (Appendix B) -/

/-- The trivial uncoded length-`m` linear PPICOD code with identity encoding matrix `1` and any
valid decoding choice `D`. -/
def identityLinearCode (F : Type*) [Semiring F] (D : Fin n → Fin m)
    (hD : prob.IsValidDecodingChoice D) : prob.LinearPPICODCode F m :=
  ⟨1, D, hD, fun i y _ ↦ y (D i), fun _ _ ↦ by simp⟩
@[simp] theorem identityLinearCode_decodeChoice (F : Type*) [Semiring F] (D : Fin n → Fin m)
    (hD : prob.IsValidDecodingChoice D) : (prob.identityLinearCode F D hD).decodeChoice = D := by
  simp [identityLinearCode]
/-- The **minimum linear code length** for a fixed decoding choice `D` (Method 1 Step b). -/
noncomputable def minCodeLength (F : Type*) [Semiring F] (D : Fin n → Fin m) : ℕ :=
  sInf {ℓ : ℕ | ∃ C : prob.LinearPPICODCode F ℓ, C.decodeChoice = D}
/-- The **minimum general code length** for a fixed decoding choice `D` (line 428). -/
noncomputable def minGenCodeLength (F : Type*) (D : Fin n → Fin m) : ℕ :=
  sInf {ℓ : ℕ | ∃ C : prob.GeneralCode F ℓ, C.decodeChoice = D}
/-- For any valid decoding choice `D`, there exists a linear PPICOD code of length
`prob.minCodeLength F D` with decoding choice `D`. -/
theorem exists_linearPPICODCode_minCodeLength (F : Type*) [Semiring F] {D : Fin n → Fin m}
    (hD : prob.IsValidDecodingChoice D) :
    ∃ C : prob.LinearPPICODCode F (prob.minCodeLength F D), C.decodeChoice = D :=
  Nat.sInf_mem (s := {ℓ : ℕ | ∃ C : prob.LinearPPICODCode F ℓ, C.decodeChoice = D})
    ⟨m, prob.identityLinearCode F D hD, rfl⟩
/-- Any linear PPICOD code `C` of length `ℓ` has `prob.minCodeLength F C.decodeChoice ≤ ℓ`. -/
theorem minCodeLength_le_of_code {F : Type*} [Semiring F] {ℓ : ℕ}
    (C : prob.LinearPPICODCode F ℓ) : prob.minCodeLength F C.decodeChoice ≤ ℓ :=
  Nat.sInf_le ⟨C, rfl⟩
/-- For any valid decoding choice `D`, `prob.minCodeLength F D ≤ m`. -/
theorem minCodeLength_le (F : Type*) [Semiring F] {D : Fin n → Fin m}
    (hD : prob.IsValidDecodingChoice D) : prob.minCodeLength F D ≤ m :=
  prob.minCodeLength_le_of_code (prob.identityLinearCode F D hD)

/-- **Remark 2(2) Optimal Index Code Length** (line 284): in `indexCodingProblem H d hd`, a pair
`(ℓ, n)` belongs to the Pareto boundary $\mathcal{R}^*$ if and only if `ℓ` equals the optimal
linear index code length `minCodeLength F d` for the prescribed decoding choice `d`. -/
theorem mem_paretoRegion_indexCodingProblem_iff (F : Type*) [Semiring F]
    (H : Fin n → Finset (Fin m)) (d : Fin n → Fin m) (hd : ∀ i : Fin n, d i ∉ H i) (ℓ : ℕ) :
    (ℓ, (n : ℝ)) ∈ (indexCodingProblem H d hd).paretoRegion F ↔
      ℓ = (indexCodingProblem H d hd).minCodeLength F d := by
  let prob := indexCodingProblem H d hd
  have hd_valid : prob.IsValidDecodingChoice d := fun i ↦ by
    simpa [prob, sideInfo_indexCodingProblem] using hd i
  have hmin_mem : (prob.minCodeLength F d, (n : ℝ)) ∈ prob.feasibleRegion F := by
    obtain ⟨C, hC⟩ := prob.exists_linearPPICODCode_minCodeLength F hd_valid
    exact ⟨C, by
      rw [hC]
      exact (satisfactionMetric_indexCodingProblem_eq_iff H d hd hd_valid).mpr rfl⟩
  have hge_n : ∀ q ∈ prob.feasibleRegion F, (n : ℝ) ≤ q.2 := by
    rintro ⟨ℓ', s'⟩ ⟨C, hCs⟩
    dsimp only at hCs ⊢
    rw [← hCs]
    calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin n, prob.prefRank i (C.decodeChoice i) :=
        sum_le_sum fun i _ ↦ one_le_prefRank_indexCodingProblem H d hd C.validChoice i
  constructor
  · rintro ⟨⟨C, hCs⟩, hnd⟩
    have hCd : C.decodeChoice = d :=
      (satisfactionMetric_indexCodingProblem_eq_iff H d hd C.validChoice).mp hCs
    have hle : prob.minCodeLength F d ≤ ℓ := hCd ▸ prob.minCodeLength_le_of_code C
    exact le_antisymm (not_lt.mp fun hlt ↦ hnd _ hmin_mem ⟨hle, le_rfl, Or.inl hlt⟩) hle
  · rintro rfl
    refine ⟨hmin_mem, fun q hq hdom ↦ ?_⟩
    have hq2_ge : (n : ℝ) ≤ q.2 := hge_n q hq
    have hq2_eq : q.2 = (n : ℝ) := le_antisymm hdom.2.1 hq2_ge
    obtain ⟨C, hCs⟩ := hq
    have hCd : C.decodeChoice = d :=
      (satisfactionMetric_indexCodingProblem_eq_iff H d hd C.validChoice).mp (hCs.trans hq2_eq)
    have hle : prob.minCodeLength F d ≤ q.1 := hCd ▸ prob.minCodeLength_le_of_code C
    rcases hdom.2.2 with hlt1 | hlt2
    · exact hlt1.not_ge hle
    · linarith
/-- For any valid decoding choice `D`, there exists a general PPICOD code of length
`prob.minGenCodeLength F D` with decoding choice `D`. -/
theorem exists_generalCode_minGenCodeLength (F : Type*) {D : Fin n → Fin m}
    (hD : prob.IsValidDecodingChoice D) :
    ∃ C : prob.GeneralCode F (prob.minGenCodeLength F D), C.decodeChoice = D :=
  Nat.sInf_mem (s := {ℓ : ℕ | ∃ C : prob.GeneralCode F ℓ, C.decodeChoice = D})
    ⟨m, ⟨id, D, hD, fun i y _ ↦ y (D i), fun _ _ ↦ rfl⟩, rfl⟩
/-- Any general PPICOD code `C` of length `ℓ` has `prob.minGenCodeLength F C.decodeChoice ≤ ℓ`. -/
theorem minGenCodeLength_le_of_code {F : Type*} {ℓ : ℕ} (C : prob.GeneralCode F ℓ) :
    prob.minGenCodeLength F C.decodeChoice ≤ ℓ := Nat.sInf_le ⟨C, rfl⟩
/-- An `n × m` matrix `B` **fits** the index-coding problem associated with decoding choice `D`
(Section III-B.1, line 398) if `B i (D i) = 1` and `B i k = 0` for all `k ∉ H_i` with `k ≠ D i`. -/
@[expose] def FitsDecodingChoice {F : Type*} [Zero F] [One F] (B : Matrix (Fin n) (Fin m) F)
    (D : Fin n → Fin m) : Prop :=
  ∀ i : Fin n, B i (D i) = 1 ∧ ∀ k ∉ prob.sideInfo i, k ≠ D i → B i k = 0
/-- Equivalently, `B` fits a valid decoding choice `D` iff every non-side-information entry `B i k`
(`k ∉ H_i`) equals `if k = D i then 1 else 0`. -/
theorem fitsDecodingChoice_iff_eq_ite {F : Type*} [Zero F] [One F]
    {B : Matrix (Fin n) (Fin m) F} {D : Fin n → Fin m} (hD : prob.IsValidDecodingChoice D) :
    prob.FitsDecodingChoice B D ↔
      ∀ (i : Fin n) (k : Fin m), k ∉ prob.sideInfo i → B i k = if k = D i then 1 else 0 := by
  refine forall_congr' fun i ↦ ⟨fun ⟨h1, h0⟩ k hk ↦ ?_, fun h ↦ ⟨?_, fun k hk hne ↦ ?_⟩⟩
  · split_ifs with hkd; exacts [hkd ▸ h1, h0 k hk hkd]
  · simpa using h (D i) (hD i)
  · simpa [hne] using h k hk
/-- Bijection between `n × m` matrices fitting a valid decoding choice `D` and arbitrary assignments
of side-information entries `∀ i : Fin n, prob.sideInfo i → F`. -/
noncomputable def fitsDecodingChoiceEquiv (F : Type*) [Zero F] [One F] (D : Fin n → Fin m)
    (hD : prob.IsValidDecodingChoice D) :
    {B : Matrix (Fin n) (Fin m) F // prob.FitsDecodingChoice B D} ≃
      ∀ i : Fin n, prob.sideInfo i → F where
  toFun B i k := B.1 i k.1
  invFun f := ⟨Matrix.of fun i k ↦ @dite _ (k ∈ prob.sideInfo i) (Classical.propDecidable _)
      (fun hk ↦ f i ⟨k, hk⟩) (fun _ ↦ if k = D i then 1 else 0),
    (prob.fitsDecodingChoice_iff_eq_ite hD).mpr fun i k hk ↦ dite_eq_right hk⟩
  left_inv B := by
    ext i k; dsimp only [Matrix.of_apply]; by_cases hk : k ∈ prob.sideInfo i
    · exact dite_eq_left hk
    · rw [dite_eq_right hk]; exact ((prob.fitsDecodingChoice_iff_eq_ite hD).mp B.2 i k hk).symm
  right_inv f := by ext i ⟨k, hk⟩; dsimp only [Matrix.of_apply]; exact dite_eq_left hk
/-- **Number of fitting matrices** (Section III-B.1, line 398): over a finite alphabet `F` of size
`q = Fintype.card F`, the number of `n × m` matrices that fit `(H_i, D(i))_{i=1}^n` equals
$q^{\sum_{i \in [1:n]} |H_i|}$. -/
theorem card_fitsDecodingChoice (F : Type*) [Zero F] [One F] [Fintype F]
    (D : Fin n → Fin m) (hD : prob.IsValidDecodingChoice D)
    [DecidablePred fun B : Matrix (Fin n) (Fin m) F ↦ prob.FitsDecodingChoice B D] :
    (univ.filter fun B : Matrix (Fin n) (Fin m) F ↦ prob.FitsDecodingChoice B D).card =
      (Fintype.card F) ^ (∑ i : Fin n, (prob.sideInfo i).card) := by
  classical
  rw [← Fintype.card_subtype, Fintype.card_congr (prob.fitsDecodingChoiceEquiv F D hD),
    Fintype.card_pi]
  simp_rw [Fintype.card_fun, Fintype.card_coe, prod_pow_eq_pow_sum]
private lemma vecMul_eq_sum {F : Type*} [Semiring F] {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin m) F) (b : Fin ℓ → F) :
    A.vecMul b = ∑ r : Fin ℓ, b r • A r := by ext j; simp [Matrix.vecMul, dotProduct]
/-- Over a field `F`, receiver `i` can decode message `j` from `A *ᵥ X` and `X_{H_i}` iff `j ∉ H_i`
and `Submodule.span F (Set.range A)` contains `v` with `v j = 1` and `v k = 0` for
`k ∈ ([1:m] \ H_i) \ {j}`. -/
theorem canDecodeMessage_iff_exists_mem_span_range {F : Type*} [Field F] {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin m) F) (i : Fin n) (j : Fin m) : prob.CanDecodeMessage A i j ↔
      j ∉ prob.sideInfo i ∧ ∃ v ∈ Submodule.span F (Set.range A), v j = 1 ∧
          ∀ k ∉ prob.sideInfo i, k ≠ j → v k = 0 := by
  rw [prob.canDecodeMessage_iff_exists_vecMul]
  refine and_congr_right fun _ ↦ ⟨fun ⟨b, h1, h0⟩ ↦
    ⟨A.vecMul b, (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨b, (vecMul_eq_sum A b).symm⟩,
      h1, h0⟩, fun ⟨v, hv, h1, h0⟩ ↦ ?_⟩
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hv
  rw [← vecMul_eq_sum A b] at h1 h0; exact ⟨b, h1, h0⟩
/-- If the row space of `A` is contained in the row space of `B`, every message decodable from `A`
is also decodable from `B`. -/
theorem CanDecodeMessage.of_span_range_le {F : Type*} [Field F] {ℓ₁ ℓ₂ : ℕ}
    {A : Matrix (Fin ℓ₁) (Fin m) F} {B : Matrix (Fin ℓ₂) (Fin m) F}
    (hle : Submodule.span F (Set.range A) ≤ Submodule.span F (Set.range B))
    {i : Fin n} {j : Fin m} (h : prob.CanDecodeMessage A i j) : prob.CanDecodeMessage B i j := by
  rw [prob.canDecodeMessage_iff_exists_mem_span_range] at h ⊢
  obtain ⟨hj, v, hv, h1, h0⟩ := h; exact ⟨hj, v, hle hv, h1, h0⟩
/-- Encoding matrices with equal row spaces over a field `F` have identical decodable messages. -/
theorem canDecodeMessage_iff_of_span_range_eq {F : Type*} [Field F] {ℓ₁ ℓ₂ : ℕ}
    {A : Matrix (Fin ℓ₁) (Fin m) F} {B : Matrix (Fin ℓ₂) (Fin m) F}
    (hspan : Submodule.span F (Set.range A) = Submodule.span F (Set.range B))
    (i : Fin n) (j : Fin m) : prob.CanDecodeMessage A i j ↔ prob.CanDecodeMessage B i j :=
  ⟨CanDecodeMessage.of_span_range_le prob hspan.le, CanDecodeMessage.of_span_range_le prob hspan.ge⟩
private lemma finrank_span_range_le {F : Type*} [DivisionRing F] {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin m) F) : Module.finrank F (Submodule.span F (Set.range A)) ≤ ℓ := by
  classical
  have h : Set.range A = ↑(univ.image fun r : Fin ℓ ↦ A r) := by
    ext v; simp only [mem_coe, mem_image, mem_univ, true_and]; exact Iff.rfl
  rw [h]; exact (finrank_span_finset_le_card _).trans (card_image_le.trans (by simp))
/-- **Minrank characterization of the minimum linear code length** (Section III-B.1, line 398):
over a field `F`, `prob.minCodeLength F D` for a valid decoding choice `D` equals the minimum
`F`-rank over all `n × m` matrices `B` that fit `(H_i, D(i))_{i=1}^n`. -/
theorem minCodeLength_eq_minRank_fitsDecodingChoice (F : Type*) [Field F]
    {D : Fin n → Fin m} (hD : prob.IsValidDecodingChoice D) : prob.minCodeLength F D =
      sInf {r : ℕ | ∃ B : Matrix (Fin n) (Fin m) F, prob.FitsDecodingChoice B D ∧ B.rank = r} := by
  classical
  let B₀ := (prob.fitsDecodingChoiceEquiv F D hD).symm 0; have hfit_nonempty :
      {r : ℕ | ∃ B : Matrix (Fin n) (Fin m) F,
        prob.FitsDecodingChoice B D ∧ B.rank = r}.Nonempty := ⟨B₀.1.rank, B₀.1, B₀.2, rfl⟩
  apply le_antisymm
  · obtain ⟨B, hBfit, hBrank⟩ := Nat.sInf_mem hfit_nonempty
    rw [← hBrank, Matrix.rank_eq_finrank_span_row, Matrix.row_def]; obtain ⟨A, ⟨-, hAspan⟩, -⟩ :=
      PaperLib.Submodule.existsUnique_isReducedRowEchelon_of_finrank_eq
        (W := Submodule.span F (Set.range B)) rfl
    have hcan : ∀ i : Fin n, prob.CanDecodeMessage A i (D i) := fun i ↦ by
      rw [prob.canDecodeMessage_iff_exists_mem_span_range, hAspan]
      exact ⟨hD i, B i, Submodule.subset_span (Set.mem_range_self i), (hBfit i).1, (hBfit i).2⟩
    simpa using prob.minCodeLength_le_of_code (LinearPPICODCode.ofCanDecode prob A D hcan)
  · obtain ⟨C, hCD⟩ := prob.exists_linearPPICODCode_minCodeLength F hD
    have hex : ∀ i : Fin n, ∃ v ∈ Submodule.span F (Set.range C.A),
        v (D i) = 1 ∧ ∀ k ∉ prob.sideInfo i, k ≠ D i → v k = 0 := fun i ↦ by
      have hci := C.canDecodeMessage prob i
      rw [hCD, prob.canDecodeMessage_iff_exists_mem_span_range] at hci; exact hci.2
    choose B hBmem hB1 hB0 using hex
    have hBfit : prob.FitsDecodingChoice (Matrix.of B) D := fun i ↦ ⟨hB1 i, hB0 i⟩
    have hBspan : Submodule.span F (Set.range (Matrix.of B)) ≤
        Submodule.span F (Set.range C.A) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hBmem i
    have hrank_le : (Matrix.of B).rank ≤ prob.minCodeLength F D := by
      rw [Matrix.rank_eq_finrank_span_row, Matrix.row_def]
      exact (Submodule.finrank_mono hBspan).trans (finrank_span_range_le C.A)
    exact le_trans (Nat.sInf_le ⟨Matrix.of B, hBfit, rfl⟩) hrank_le
/-- The collection $\mathcal{R}_1$ of pairs generated by **Method 1** (Section III-B.1). -/
@[expose] noncomputable def method1Region (F : Type*) [Semiring F] : Set (ℕ × ℝ) :=
  Set.range fun D : prob.ValidDecodingChoice ↦
    (prob.minCodeLength F D.1, prob.satisfactionMetric D.1)
/-- The collection $\mathcal{R}_{1,\mathrm{gen}}$ of general pairs generated by Method 1. -/
@[expose] noncomputable def genMethod1Region (F : Type*) : Set (ℕ × ℝ) :=
  Set.range fun D : prob.ValidDecodingChoice ↦
    (prob.minGenCodeLength F D.1, prob.satisfactionMetric D.1)
/-- **Appendix B, Step 1** (line 694): $\mathcal{R}_1 \subseteq \mathcal{R}$. -/
theorem method1Region_subset_feasibleRegion (F : Type*) [Semiring F] :
    prob.method1Region F ⊆ prob.feasibleRegion F := by
  rintro _ ⟨D, rfl⟩
  obtain ⟨C, hC⟩ := prob.exists_linearPPICODCode_minCodeLength F D.2; exact ⟨C, by rw [hC]⟩
/-- **Appendix B, Step 2** (lines 695–698): $\mathcal{R}^* \subseteq \mathcal{R}_1$. -/
theorem paretoRegion_subset_method1Region (F : Type*) [Semiring F] :
    prob.paretoRegion F ⊆ prob.method1Region F := by
  rintro ⟨ℓ, s⟩ ⟨⟨C, hs⟩, hndom⟩; dsimp only at C hs; subst hs
  let D : prob.ValidDecodingChoice := ⟨C.decodeChoice, C.validChoice⟩
  let ℓ' : ℕ := prob.minCodeLength F D.1
  have hmem1 : (ℓ', prob.satisfactionMetric D.1) ∈ prob.method1Region F := ⟨D, rfl⟩
  have hmemR : (ℓ', prob.satisfactionMetric D.1) ∈ prob.feasibleRegion F :=
    prob.method1Region_subset_feasibleRegion F hmem1
  have hle : ℓ' ≤ ℓ := prob.minCodeLength_le_of_code C
  have heq : ℓ' = ℓ := le_antisymm hle (not_lt.mp fun hlt ↦
    hndom (ℓ', prob.satisfactionMetric D.1) hmemR ⟨hle, le_rfl, Or.inl hlt⟩)
  rwa [heq] at hmem1
/-- **Proposition 5** (, line 382; Appendix B , lines
692–699): $\mathcal{R}_1^* = \mathcal{R}^*$. -/
theorem paretoBoundary_method1Region_eq_paretoRegion (F : Type*) [Semiring F] :
    paretoBoundary (prob.method1Region F) = prob.paretoRegion F :=
  prob.paretoBoundary_eq_paretoRegion_of_subset F
    (prob.paretoRegion_subset_method1Region F) (prob.method1Region_subset_feasibleRegion F)
/-- General inclusion $\mathcal{R}_{1,\mathrm{gen}} \subseteq \mathcal{R}_{\mathrm{gen}}$. -/
theorem genMethod1Region_subset_genFeasibleRegion (F : Type*) :
    prob.genMethod1Region F ⊆ prob.genFeasibleRegion F := by
  rintro _ ⟨D, rfl⟩
  obtain ⟨C, hC⟩ := prob.exists_generalCode_minGenCodeLength F D.2; exact ⟨C, by rw [hC]⟩
/-- General inclusion $\mathcal{R}_{\mathrm{gen}}^* \subseteq \mathcal{R}_{1,\mathrm{gen}}$. -/
theorem genParetoRegion_subset_genMethod1Region (F : Type*) :
    prob.genParetoRegion F ⊆ prob.genMethod1Region F := by
  rintro ⟨ℓ, s⟩ ⟨⟨C, hs⟩, hndom⟩; dsimp only at C hs; subst hs
  let D : prob.ValidDecodingChoice := ⟨C.decodeChoice, C.validChoice⟩
  let ℓ' : ℕ := prob.minGenCodeLength F D.1
  have hmem1 : (ℓ', prob.satisfactionMetric D.1) ∈ prob.genMethod1Region F := ⟨D, rfl⟩
  have hmemR : (ℓ', prob.satisfactionMetric D.1) ∈ prob.genFeasibleRegion F :=
    prob.genMethod1Region_subset_genFeasibleRegion F hmem1
  have hle : ℓ' ≤ ℓ := prob.minGenCodeLength_le_of_code C
  have heq : ℓ' = ℓ := le_antisymm hle (not_lt.mp fun hlt ↦
    hndom (ℓ', prob.satisfactionMetric D.1) hmemR ⟨hle, le_rfl, Or.inl hlt⟩)
  rwa [heq] at hmem1
/-- **Proposition 5 for general (non-linear) encodings** (Section III-B, line 428):
$\mathcal{R}_{1,\mathrm{gen}}^* = \mathcal{R}_{\mathrm{gen}}^*$. -/
theorem paretoBoundary_genMethod1Region_eq_genParetoRegion (F : Type*) :
    paretoBoundary (prob.genMethod1Region F) = prob.genParetoRegion F :=
  prob.paretoBoundary_eq_genParetoRegion_of_subset F
    (prob.genParetoRegion_subset_genMethod1Region F)
    (prob.genMethod1Region_subset_genFeasibleRegion F)

/-! ### 3. Method 2: Code-Centric Calculation, RREF Criterion, and Proposition 6 (Appendix D) -/

/-- Restriction of `x : Fin m → F` to `[1:m] \ H_i` ($\boldsymbol{X}_{\setminus H_i}$). -/
def restrictUnknown {F : Type*} (i : Fin n) (x : Fin m → F) : prob.unknownMessages i → F :=
  fun j ↦ x j.1
/-- Submatrix $\boldsymbol{A}_{\setminus H_i}$ of `A` with side-information columns `H_i` removed.
-/
def submatrixComplSideInfo {F : Type*} {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin m) F) (i : Fin n) :
    Matrix (Fin ℓ) (prob.unknownMessages i) F := A.submatrix id Subtype.val
/-- Submatrix $\boldsymbol{A}_{H_i}$ of `A` retaining only the side-information columns `H_i`. -/
def submatrixSideInfo {F : Type*} {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin m) F) (i : Fin n) :
    Matrix (Fin ℓ) (prob.sideInfo i) F := A.submatrix id Subtype.val
/-- **Appendix D broadcast decomposition** (line 712):
$\boldsymbol{A}\boldsymbol{X} = \boldsymbol{A}_{\setminus H_i}\boldsymbol{X}_{\setminus H_i} +
\boldsymbol{A}_{H_i}\boldsymbol{X}_{H_i}$. -/
theorem mulVec_eq_submatrixComplSideInfo_add_submatrixSideInfo {F : Type*} [Semiring F] {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin m) F) (i : Fin n) (x : Fin m → F) : A.mulVec x =
      (prob.submatrixComplSideInfo A i).mulVec (prob.restrictUnknown i x) +
        (prob.submatrixSideInfo A i).mulVec (prob.restrictSideInfo i x) := by
  ext r; have hunk : prob.unknownMessages i = univ \ prob.sideInfo i := by ext j; simp
  simp only [mulVec, dotProduct, Pi.add_apply, submatrixComplSideInfo, submatrixSideInfo,
    submatrix_apply, id_eq, restrictUnknown, restrictSideInfo_apply]
  rw [sum_coe_sort (prob.unknownMessages i) (fun j ↦ A r j * x j),
    sum_coe_sort (prob.sideInfo i) (fun j ↦ A r j * x j), hunk]
  exact (sum_sdiff (subset_univ (prob.sideInfo i))).symm
/-- Column-indexed version of $\boldsymbol{A}_{\setminus H_i}$ indexed by
`Fin (prob.unknownMessages i).card` via `Finset.orderEmbOfFin`. -/
noncomputable def complSideInfoMatrix {F : Type*} {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin m) F) (i : Fin n) :
    Matrix (Fin ℓ) (Fin (prob.unknownMessages i).card) F :=
  A.submatrix id ((prob.unknownMessages i).orderEmbOfFin rfl)
/-- Position $D'(i)$ in $\boldsymbol{A}_{\setminus H_i}$ corresponding to
$j \in [1:m] \setminus H_i$ (Appendix D, line 717). -/
noncomputable def unknownMessagePos (i : Fin n) {j : Fin m}
    (hj : j ∈ prob.unknownMessages i) : Fin (prob.unknownMessages i).card :=
  ((prob.unknownMessages i).orderIsoOfFin rfl).symm ⟨j, hj⟩
@[simp] theorem orderEmbOfFin_unknownMessagePos (i : Fin n) {j : Fin m}
    (hj : j ∈ prob.unknownMessages i) :
    (prob.unknownMessages i).orderEmbOfFin rfl (prob.unknownMessagePos i hj) = j := by
  exact congr_arg Subtype.val
    (((prob.unknownMessages i).orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
/-- **Appendix D linear system decodability criterion** (lines 715–717): over a field `F`, receiver
`i` can decode `j ∈ [1:m] \ H_i` iff `Pi.single (prob.unknownMessagePos i hj) 1` lies in the row
space of $\boldsymbol{A}_{\setminus H_i}$. -/
theorem canDecodeMessage_iff_single_mem_span_complSideInfoMatrix {F : Type*} [Field F] {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin m) F) (i : Fin n) {j : Fin m} (hj : j ∈ prob.unknownMessages i) :
    prob.CanDecodeMessage A i j ↔ Pi.single (prob.unknownMessagePos i hj) (1 : F) ∈
        Submodule.span F (Set.range (prob.complSideInfoMatrix A i)) := by
  classical
  have hj_not : j ∉ prob.sideInfo i := prob.mem_unknownMessages_iff.mp hj
  rw [prob.canDecodeMessage_iff_exists_vecMul, and_iff_right hj_not]
  erw [Submodule.mem_span_range_iff_exists_fun F]
  refine exists_congr fun b ↦ ?_; rw [← vecMul_eq_sum (prob.complSideInfoMatrix A i) b]
  constructor
  · rintro ⟨h1, h0⟩; ext c
    let kc : Fin m := (prob.unknownMessages i).orderEmbOfFin rfl c
    have hkc_not : kc ∉ prob.sideInfo i :=
      prob.mem_unknownMessages_iff.mp ((prob.unknownMessages i).orderEmbOfFin_mem rfl c)
    change (A.vecMul b) kc = (Pi.single (prob.unknownMessagePos i hj) (1 : F) : Fin _ → F) c
    by_cases hcj : c = prob.unknownMessagePos i hj
    · subst hcj; simpa [kc] using h1
    · have hne : kc ≠ j := fun h ↦ hcj <|
        ((prob.unknownMessages i).orderEmbOfFin rfl).injective
          (h.trans (prob.orderEmbOfFin_unknownMessagePos i hj).symm)
      rw [h0 kc hkc_not hne, Pi.single_eq_of_ne hcj]
  · intro hvec; refine ⟨?_, fun k hk hne ↦ ?_⟩
    · have h := congr_fun hvec (prob.unknownMessagePos i hj)
      have hval : ((prob.complSideInfoMatrix A i).vecMul b) (prob.unknownMessagePos i hj) =
          (A.vecMul b) j := by simp [complSideInfoMatrix, Matrix.vecMul, dotProduct]
      rwa [hval, Pi.single_eq_same] at h
    · have hk_mem : k ∈ prob.unknownMessages i := prob.mem_unknownMessages_iff.mpr hk
      have h := congr_fun hvec (prob.unknownMessagePos i hk_mem)
      have hne' : prob.unknownMessagePos i hk_mem ≠ prob.unknownMessagePos i hj := fun heq ↦
        hne (by simpa using congr_arg ((prob.unknownMessages i).orderEmbOfFin rfl) heq)
      have hval : ((prob.complSideInfoMatrix A i).vecMul b) (prob.unknownMessagePos i hk_mem) =
          (A.vecMul b) k := by simp [complSideInfoMatrix, Matrix.vecMul, dotProduct]
      rwa [hval, Pi.single_eq_of_ne hne'] at h
/-- **Method 2 Steps b2–b3 and Appendix D RREF unit-row criterion** (lines 407–408 and 717):
if `R` is any reduced row-echelon matrix with no zero rows whose row space equals the row space of
$\boldsymbol{A}_{\setminus H_i}$, then receiver `i` can decode `j ∈ [1:m] \ H_i` iff `R` contains a
unit row `R s = Pi.single (prob.unknownMessagePos i hj) 1`. -/
theorem canDecodeMessage_iff_exists_unit_row_isReducedRowEchelon {F : Type*} [Field F]
    {ℓ r : ℕ} (A : Matrix (Fin ℓ) (Fin m) F) (i : Fin n) {j : Fin m}
    (hj : j ∈ prob.unknownMessages i) {R : Matrix (Fin r) (Fin (prob.unknownMessages i).card) F}
    (hR : R.IsReducedRowEchelon) (hR0 : ∀ s, R s ≠ 0) (hspan : Submodule.span F (Set.range R) =
      Submodule.span F (Set.range (prob.complSideInfoMatrix A i))) : prob.CanDecodeMessage A i j ↔
      ∃ s : Fin r, R s = Pi.single (prob.unknownMessagePos i hj) 1 := by
  classical
  rw [prob.canDecodeMessage_iff_single_mem_span_complSideInfoMatrix A i hj, ← hspan]
  refine ⟨fun hw ↦ ?_, fun ⟨s, hs⟩ ↦ hs ▸ Submodule.subset_span (Set.mem_range_self s)⟩
  obtain ⟨p, ⟨hp_mono, hp⟩, -⟩ :=
    PaperLib.Matrix.IsRowEchelon.existsUnique_strictMono_isLeadingEntry hR.isRowEchelon hR0
  have hj'_range : prob.unknownMessagePos i hj ∈ Set.range p := by
    rw [← PaperLib.Matrix.IsReducedRowEchelon.exists_mem_span_range_leading_iff
      hR hp (prob.unknownMessagePos i hj)]
    refine ⟨Pi.single (prob.unknownMessagePos i hj) 1, hw, fun c hc ↦ by simp [hc.ne], by simp⟩
  obtain ⟨s, hs⟩ := hj'_range; refine ⟨s, ?_⟩; rw [← hs] at hw ⊢
  have hexp := PaperLib.Matrix.IsReducedRowEchelon.eq_sum_apply_smul_of_mem_span_range hR hp hw
  rw [sum_eq_single s] at hexp
  · simpa using hexp.symm
  · intro t _ hts; simp [Pi.single_eq_of_ne (hp_mono.injective.ne hts)]
  · intro hnot; exact absurd (mem_univ s) hnot
/-- **Method 2 Steps b2–b3 via Gauss–Jordan elimination** (`TauCeti.rowReduceMatrix`, lines 407–408
and 717): receiver `i` can decode `j ∈ [1:m] \ H_i` from `A` iff
`TauCeti.rowReduceMatrix (List.ofFn (prob.complSideInfoMatrix A i))` has a row equal to
`Pi.single (prob.unknownMessagePos i hj) 1`. -/
theorem canDecodeMessage_iff_exists_unit_row_rowReduceMatrix {F : Type*} [Field F] [DecidableEq F]
    {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin m) F) (i : Fin n) {j : Fin m}
    (hj : j ∈ prob.unknownMessages i) : prob.CanDecodeMessage A i j ↔
      ∃ s, TauCeti.rowReduceMatrix (List.ofFn (prob.complSideInfoMatrix A i)) s =
        Pi.single (prob.unknownMessagePos i hj) 1 := by
  let L := List.ofFn (prob.complSideInfoMatrix A i)
  have hspan : Submodule.span F (Set.range (TauCeti.rowReduceMatrix L)) =
      Submodule.span F (Set.range (prob.complSideInfoMatrix A i)) := by
    have hr := TauCeti.range_row_rowReduceMatrix L
    rw [Matrix.row_def] at hr; rw [hr, TauCeti.span_rowReduce]
    congr 1; ext v; exact List.mem_ofFn' _ v
  exact prob.canDecodeMessage_iff_exists_unit_row_isReducedRowEchelon A i hj
    (TauCeti.isReducedRowEchelon_rowReduceMatrix L)
    (fun s ↦ (TauCeti.isLeadingEntry_rowReduceMatrix L s).row_ne_zero) hspan
end PPICODProblem

/-! ### 4. Non-Zero Row Counting and Enumeration of $m \times m$ RREF Matrices (Step a) -/

/-- The set of indices of non-all-zero rows of an `ℓ × m` matrix `A`. -/
noncomputable def nonzeroRowsFinset {ℓ m : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin ℓ) (Fin m) R) : Finset (Fin ℓ) :=
  @Finset.filter (Fin ℓ) (fun r ↦ A r ≠ 0) (fun _ ↦ Classical.propDecidable _) univ
@[simp] theorem mem_nonzeroRowsFinset_iff {ℓ m : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin ℓ) (Fin m) R} {r : Fin ℓ} :
    r ∈ nonzeroRowsFinset A ↔ A r ≠ 0 := by simp [nonzeroRowsFinset]
/-- The number $\ell$ of non-all-zero rows of a matrix `A` (Method 2 Step c, line 411). -/
noncomputable def numNonzeroRows {ℓ m : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin ℓ) (Fin m) R) : ℕ := (nonzeroRowsFinset A).card
/-- The number of non-all-zero rows of an `ℓ × m` matrix is at most `ℓ`. -/
theorem numNonzeroRows_le {ℓ m : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin ℓ) (Fin m) R) :
    numNonzeroRows A ≤ ℓ := by simpa [numNonzeroRows] using card_le_univ (nonzeroRowsFinset A)
@[simp] theorem numNonzeroRows_eq_zero_iff {ℓ m : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin ℓ) (Fin m) R} : numNonzeroRows A = 0 ↔ A = 0 := by
  rw [numNonzeroRows, card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_nonzeroRowsFinset_iff, not_not]
  exact ⟨fun h ↦ funext h, fun h r ↦ congr_fun h r⟩
/-- In any row-echelon matrix `A`, row `r` is non-zero if and only if `r.1 < numNonzeroRows A`. -/
theorem row_ne_zero_iff_lt_numNonzeroRows {ℓ m : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin ℓ) (Fin m) R} (hA : A.IsRowEchelon) (r : Fin ℓ) :
    A r ≠ 0 ↔ r.1 < numNonzeroRows A := by
  constructor
  · intro hr
    have hsub : Iic r ⊆ nonzeroRowsFinset A := fun s hs ↦ by
      rw [mem_nonzeroRowsFinset_iff]; intro hs0; apply hr
      rcases (mem_Iic.mp hs).eq_or_lt with rfl | hlt
      exacts [hs0, hA.row_eq_zero_of_lt hlt hs0]
    simpa [numNonzeroRows, Nat.succ_le_iff] using card_le_card hsub
  · intro hlt hr0
    have hsub : nonzeroRowsFinset A ⊆ Iio r := fun s hs ↦ by
      have hs0 : A s ≠ 0 := mem_nonzeroRowsFinset_iff.mp hs; rw [mem_Iio]; by_contra! hrs
      rcases hrs.eq_or_lt with rfl | hlt'
      exacts [hs0 hr0, hs0 (hA.row_eq_zero_of_lt hlt' hr0)]
    have hcard := card_le_card hsub; simp only [Fin.card_Iio] at hcard; exact hlt.not_ge hcard
/-- Top-`k` row submatrix of an `ℓ × m` matrix `A` for `k ≤ ℓ`. -/
def takeRows {ℓ m : ℕ} {R : Type*} (A : Matrix (Fin ℓ) (Fin m) R) (k : ℕ) (hk : k ≤ ℓ) :
    Matrix (Fin k) (Fin m) R := Matrix.of fun i j ↦ A (i.castLE hk) j
/-- Pad a `k × m` matrix `M` with trailing zero rows to form an `ℓ × m` matrix. -/
def padZeroRows {k m : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin k) (Fin m) R) (ℓ : ℕ) :
    Matrix (Fin ℓ) (Fin m) R := Matrix.of fun i j ↦ if h : i.1 < k then M ⟨i.1, h⟩ j else 0
@[simp] theorem padZeroRows_row_of_lt {k m ℓ : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin k) (Fin m) R) {i : Fin ℓ} (hi : i.1 < k) :
    padZeroRows M ℓ i = M ⟨i.1, hi⟩ := by ext j; simp [padZeroRows, hi]
@[simp] theorem padZeroRows_row_of_not_lt {k m ℓ : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin k) (Fin m) R) {i : Fin ℓ} (hi : ¬ i.1 < k) :
    padZeroRows M ℓ i = 0 := by ext j; simp [padZeroRows, hi]
/-- Padding a reduced row-echelon matrix `M` with trailing zero rows preserves
`Matrix.IsReducedRowEchelon`. -/
theorem padZeroRows_isReducedRowEchelon {k m ℓ : ℕ} {R : Type*} [Zero R] [One R]
    {M : Matrix (Fin k) (Fin m) R} (hM : M.IsReducedRowEchelon) :
    (padZeroRows M ℓ).IsReducedRowEchelon where
  isRowEchelon i₁ i₂ hlt j₂ hz := by
    dsimp only [padZeroRows, Matrix.of_apply]; split_ifs with hi₂
    · have hi₁ : i₁.1 < k := lt_trans hlt hi₂
      exact hM.isRowEchelon (i₁ := ⟨i₁.1, hi₁⟩) (i₂ := ⟨i₂.1, hi₂⟩) hlt fun j₁ hj₁ ↦ by
        simpa [padZeroRows, hi₁] using hz j₁ hj₁
    · rfl
  eq_one i c hc := by
    by_cases hi : i.1 < k
    · have hc' : M.IsLeadingEntry ⟨i.1, hi⟩ c := by
        simpa [IsLeadingEntry, padZeroRows_row_of_lt M hi] using hc
      simpa [padZeroRows, hi] using hM.eq_one hc'
    · exact absurd (congr_fun (padZeroRows_row_of_not_lt M hi) c) hc.2
  eq_zero i₁ i₂ c hlt hc := by
    by_cases hi₂ : i₂.1 < k
    · have hi₁ : i₁.1 < k := lt_trans hlt hi₂
      have hc' : M.IsLeadingEntry ⟨i₂.1, hi₂⟩ c := by
        simpa [IsLeadingEntry, padZeroRows_row_of_lt M hi₂] using hc
      simpa [padZeroRows, hi₁] using hM.eq_zero (i₁ := ⟨i₁.1, hi₁⟩) (i₂ := ⟨i₂.1, hi₂⟩) hlt hc'
    · exact absurd (congr_fun (padZeroRows_row_of_not_lt M hi₂) c) hc.2
/-- When `M : Matrix (Fin k) (Fin m) R` has no zero rows and `k ≤ ℓ`, `padZeroRows M ℓ` has
exactly `k` non-zero rows. -/
theorem numNonzeroRows_padZeroRows {k m ℓ : ℕ} {R : Type*} [Zero R]
    {M : Matrix (Fin k) (Fin m) R} (h0 : ∀ i, M i ≠ 0) (hk : k ≤ ℓ) :
    numNonzeroRows (padZeroRows M ℓ) = k := by
  have hfilter : nonzeroRowsFinset (padZeroRows M ℓ) = univ.filter (fun i : Fin ℓ ↦ i.1 < k) := by
    ext i; rw [mem_nonzeroRowsFinset_iff, mem_filter, and_iff_right (mem_univ i)]
    by_cases hi : i.1 < k
    · rw [padZeroRows_row_of_lt M hi]; exact iff_of_true (h0 ⟨i.1, hi⟩) hi
    · rw [padZeroRows_row_of_not_lt M hi]; simp [hi]
  rw [numNonzeroRows, hfilter]; have hbij : (univ.filter fun i : Fin ℓ ↦ i.1 < k) =
      univ.map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun hi ↦ Exists.intro (⟨i.1, hi⟩ : Fin k) rfl, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [hbij, card_map, card_univ, Fintype.card_fin]
/-- When `k ≤ ℓ`, padding `M : Matrix (Fin k) (Fin m) F` with zero rows preserves its row space. -/
theorem span_range_padZeroRows {k m ℓ : ℕ} {F : Type*} [Semiring F]
    (M : Matrix (Fin k) (Fin m) F) (hk : k ≤ ℓ) :
    Submodule.span F (Set.range (padZeroRows M ℓ)) = Submodule.span F (Set.range M) := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; by_cases hi : i.1 < k
    · rw [padZeroRows_row_of_lt M hi]
      exact Submodule.subset_span (Set.mem_range_self (f := M) (⟨i.1, hi⟩ : Fin k))
    · rw [padZeroRows_row_of_not_lt M hi]; exact zero_mem _
  · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
    have hrow : padZeroRows M ℓ (r.castLE hk) = M r := padZeroRows_row_of_lt M r.2
    rw [← hrow]; exact Submodule.subset_span (Set.mem_range_self (r.castLE hk))
/-- For any row-echelon matrix `A`, `takeRows A (numNonzeroRows A) (numNonzeroRows_le A)` has the
same row space as `A`. -/
theorem span_range_takeRows_numNonzeroRows {ℓ m : ℕ} {F : Type*} [Semiring F]
    {A : Matrix (Fin ℓ) (Fin m) F} (hA : A.IsRowEchelon) :
    Submodule.span F (Set.range (takeRows A (numNonzeroRows A) (numNonzeroRows_le A))) =
      Submodule.span F (Set.range A) := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i.castLE (numNonzeroRows_le A), rfl⟩
  · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; by_cases hr : r.1 < numNonzeroRows A
    · exact Submodule.subset_span ⟨⟨r.1, hr⟩, rfl⟩
    · rw [not_not.mp ((row_ne_zero_iff_lt_numNonzeroRows hA r).not.mpr hr)]; exact zero_mem _
/-- For any reduced row-echelon matrix `A` with `numNonzeroRows A = k` (`hk : k ≤ ℓ`), its top `k`
rows form a reduced row-echelon matrix with no zero rows. -/
theorem takeRows_isReducedRowEchelon {ℓ m k : ℕ} {R : Type*} [Zero R] [One R]
    {A : Matrix (Fin ℓ) (Fin m) R} (hA : A.IsReducedRowEchelon) (hk : k ≤ ℓ)
    (hnum : numNonzeroRows A = k) :
    (takeRows A k hk).IsReducedRowEchelon ∧ ∀ i, takeRows A k hk i ≠ 0 := by
  exact ⟨⟨fun i₁ i₂ hlt j₂ hz ↦ hA.isRowEchelon (i₁ := i₁.castLE hk) (i₂ := i₂.castLE hk) hlt hz,
    fun i c hc ↦ hA.eq_one (i := i.castLE hk) hc,
    fun i₁ i₂ c hlt hc ↦ hA.eq_zero (i₁ := i₁.castLE hk) (i₂ := i₂.castLE hk) hlt hc⟩,
    fun i ↦ (row_ne_zero_iff_lt_numNonzeroRows hA.isRowEchelon (i.castLE hk)).mpr (hnum ▸ i.2)⟩
/-- Bijection between `ℓ × m` reduced row-echelon matrices with `k` non-zero rows (`k ≤ ℓ`) and
`k × m` reduced row-echelon matrices with no zero rows. -/
noncomputable def reducedRowEchelonOfNumNonzeroRowsEquiv (R : Type*) [Zero R] [One R]
    {ℓ m k : ℕ} (hk : k ≤ ℓ) :
    {A : Matrix (Fin ℓ) (Fin m) R // A.IsReducedRowEchelon ∧ numNonzeroRows A = k} ≃
      {M : Matrix (Fin k) (Fin m) R // M.IsReducedRowEchelon ∧ ∀ i, M i ≠ 0} where
  toFun A := ⟨takeRows A.1 k hk, takeRows_isReducedRowEchelon A.2.1 hk A.2.2⟩
  invFun M := ⟨padZeroRows M.1 ℓ, padZeroRows_isReducedRowEchelon M.2.1,
    numNonzeroRows_padZeroRows M.2.2 hk⟩
  left_inv A := by
    ext r j; dsimp only [padZeroRows, takeRows, Matrix.of_apply]; split_ifs with hr
    · rfl
    · have hr' : ¬ r.1 < numNonzeroRows A.1 := by rwa [A.2.2]
      have hr0 := not_not.mp ((row_ne_zero_iff_lt_numNonzeroRows A.2.1.isRowEchelon r).not.mpr hr')
      exact (congr_fun hr0 j).symm
  right_inv M := by ext i j; simp [takeRows, padZeroRows]
/-- **Method 2 Step a matrix count** (Section III-B.2, line 424): over a finite field `F` of size
`q = Fintype.card F`, the number of non-zero `m × m` matrices in reduced row-echelon form equals
$\sum_{k=1}^m \binom{m}{k}_q$. -/
theorem card_isReducedRowEchelon_ne_zero (F : Type*) [DivisionRing F] [Fintype F] (m : ℕ)
    [DecidablePred fun A : Matrix (Fin m) (Fin m) F ↦ A.IsReducedRowEchelon ∧ A ≠ 0] :
    (univ.filter fun A : Matrix (Fin m) (Fin m) F ↦ A.IsReducedRowEchelon ∧ A ≠ 0).card =
      ∑ k ∈ Icc 1 m, qBinom (Fintype.card F) m k := by
  classical
  let S := univ.filter fun A : Matrix (Fin m) (Fin m) F ↦ A.IsReducedRowEchelon ∧ A ≠ 0
  have hmaps : ∀ A ∈ S, numNonzeroRows A ∈ Icc 1 m := fun A hA ↦ by
    rw [mem_Icc, Nat.one_le_iff_ne_zero, ne_eq, numNonzeroRows_eq_zero_iff]
    exact ⟨(mem_filter.mp hA).2.2, numNonzeroRows_le A⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun k hk ↦ ?_; have hkm : k ≤ m := (mem_Icc.mp hk).2
  have hk1 : 1 ≤ k := (mem_Icc.mp hk).1; have hfiber : S.filter (fun A ↦ numNonzeroRows A = k) =
      univ.filter (fun A : Matrix (Fin m) (Fin m) F ↦
        A.IsReducedRowEchelon ∧ numNonzeroRows A = k) := by
    ext A; simp only [S, mem_filter, mem_univ, true_and, and_assoc]
    refine and_congr_right fun _ ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun h0 ↦ ?_, h⟩⟩
    rw [← numNonzeroRows_eq_zero_iff, h] at h0; omega
  rw [hfiber, ← Fintype.card_subtype,
    Fintype.card_congr (reducedRowEchelonOfNumNonzeroRowsEquiv F hkm),
    Fintype.card_subtype, PaperLib.Matrix.card_isReducedRowEchelon]

private lemma sq_add_one_le_four_mul_two_pow (m : ℕ) : (m + 1) ^ 2 ≤ 4 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | _ | k
    · norm_num
    · norm_num
    · have h1 : (k + 3 + 1) ^ 2 ≤ 2 * (k + 3) ^ 2 := by
        have hident : (k + 3 + 1) ^ 2 + k ^ 2 + 4 * k + 2 = 2 * (k + 3) ^ 2 := by ring
        omega
      calc (k + 3 + 1) ^ 2 ≤ 2 * (k + 3) ^ 2 := h1
        _ ≤ 2 * (4 * 2 ^ (k + 2)) := Nat.mul_le_mul_left 2 ih
        _ = 4 * 2 ^ (k + 3) := by ring

/-- **Method 2 Step a asymptotic bound** (Section III-B.2, line 424): over any finite field `F` of
size `q = Fintype.card F`, the number of non-zero `m × m` RREF matrices satisfies
$\sum_{k=1}^m \binom{m}{k}_q \le 2\,C(q)\,q^{(m+1)^2/4} = \mathcal{O}(q^{(m+1)^2/4})$. -/
theorem card_isReducedRowEchelon_ne_zero_le (F : Type*) [DivisionRing F] [Fintype F] (m : ℕ)
    [DecidablePred fun A : Matrix (Fin m) (Fin m) F ↦ A.IsReducedRowEchelon ∧ A ≠ 0] :
    ((univ.filter fun A : Matrix (Fin m) (Fin m) F ↦ A.IsReducedRowEchelon ∧ A ≠ 0).card : ℝ) ≤
      2 * qBinomConst (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (((m + 1 : ℝ) ^ 2) / 4) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2_nat : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq2 : (2 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr hq2_nat
  have hq1 : (1 : ℝ) < q := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  rw [card_isReducedRowEchelon_ne_zero]
  push_cast
  have hcast : ∑ k ∈ Icc 1 m, ((qBinom (Fintype.card F) m k : ℕ) : ℝ) =
      ∑ k ∈ Icc 1 m, qBinom q m k :=
    sum_congr rfl fun k _ ↦ qBinom_natCast (Fintype.card F) m k
  rw [hcast]
  have hsub : ∑ k ∈ Icc 1 m, qBinom q m k ≤ ∑ k ∈ range (m + 1), qBinom q m k :=
    sum_le_sum_of_subset_of_nonneg (fun k hk ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2))
      (fun k _ _ ↦ qBinom_nonneg hq0.le m k)
  have hmid := sum_qBinom_le_mul_qBinomConst_mul_pow_middle hq1 m
  have hlin : (m + 1 : ℝ) ≤ 2 * q ^ ((m : ℝ) / 2) := by
    have hsq_nat : ((m + 1 : ℝ)) ^ 2 ≤ 4 * (2 : ℝ) ^ m := by
      exact_mod_cast sq_add_one_le_four_mul_two_pow m
    have h2pow : (2 : ℝ) ^ m = ((2 : ℝ) ^ ((m : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_natCast ((2 : ℝ) ^ ((m : ℝ) / 2)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have hsq2 : ((m + 1 : ℝ)) ^ 2 ≤ (2 * (2 : ℝ) ^ ((m : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, ← h2pow]; linarith
    have hle2 : (m + 1 : ℝ) ≤ 2 * (2 : ℝ) ^ ((m : ℝ) / 2) :=
      le_of_sq_le_sq hsq2 (by positivity)
    have hrpow : (2 : ℝ) ^ ((m : ℝ) / 2) ≤ q ^ ((m : ℝ) / 2) :=
      Real.rpow_le_rpow (by norm_num) hq2 (by positivity)
    linarith
  have hexp_le : (((m / 2) * (m - m / 2) : ℕ) : ℝ) + (m : ℝ) / 2 ≤ ((m + 1 : ℝ) ^ 2) / 4 := by
    have hm : ((m / 2 : ℕ) : ℝ) + ((m - m / 2 : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le (Nat.div_le_self m 2)
    have hsq : 0 ≤ (((m / 2 : ℕ) : ℝ) - ((m - m / 2 : ℕ) : ℝ)) ^ 2 := sq_nonneg _
    have hreal : (4 : ℝ) * (((m / 2) * (m - m / 2) : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
      push_cast; nlinarith
    nlinarith
  have hqpow : q ^ ((m / 2) * (m - m / 2)) * q ^ ((m : ℝ) / 2) ≤ q ^ (((m + 1 : ℝ) ^ 2) / 4) := by
    rw [← Real.rpow_natCast q, ← Real.rpow_add hq0]
    exact Real.rpow_le_rpow_of_exponent_le hq1.le hexp_le
  have hCpos : 0 < qBinomConst q := qBinomConst_pos hq1
  calc ∑ k ∈ Icc 1 m, qBinom q m k
      ≤ ∑ k ∈ range (m + 1), qBinom q m k := hsub
    _ ≤ (m + 1 : ℝ) * qBinomConst q * q ^ ((m / 2) * (m - m / 2)) := hmid
    _ ≤ (2 * q ^ ((m : ℝ) / 2)) * qBinomConst q * q ^ ((m / 2) * (m - m / 2)) := by
        have hpos : 0 ≤ qBinomConst q * q ^ ((m / 2) * (m - m / 2)) := by positivity
        nlinarith
    _ = 2 * qBinomConst q * (q ^ ((m / 2) * (m - m / 2)) * q ^ ((m : ℝ) / 2)) := by ring
    _ ≤ 2 * qBinomConst q * q ^ (((m + 1 : ℝ) ^ 2) / 4) := by
        exact mul_le_mul_of_nonneg_left hqpow (by positivity)

/-! ### 5. Method 2 Region $\mathcal{R}_2$, Proposition 6, and $\mathcal{R}_1 \neq \mathcal{R}_2$ -/

namespace PPICODProblem
variable {n m : ℕ} (prob : PPICODProblem n m)
/-- The set of messages decodable by receiver `i` from `A` (Method 2 Step b3, line 408). -/
noncomputable def decodableMessages {F : Type*} [Semiring F] {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin m) F) (i : Fin n) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun j ↦ prob.CanDecodeMessage A i j)
    (fun _ ↦ Classical.propDecidable _) univ
@[simp] theorem mem_decodableMessages_iff {F : Type*} [Semiring F] {ℓ : ℕ}
    {A : Matrix (Fin ℓ) (Fin m) F} {i : Fin n} {j : Fin m} :
    j ∈ prob.decodableMessages A i ↔ prob.CanDecodeMessage A i j := by simp [decodableMessages]
/-- Every receiver `i ∈ [1:n]` can decode at least one unknown message from `A`. -/
@[expose] def AllReceiversCanDecode {F : Type*} [Semiring F] {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin m) F) : Prop :=
  ∀ i : Fin n, ∃ j : Fin m, prob.CanDecodeMessage A i j
/-- If `prob.AllReceiversCanDecode A`, then `prob.decodableMessages A i` is nonempty for all `i`. -/
theorem AllReceiversCanDecode.decodableMessages_nonempty {F : Type*} [Semiring F] {ℓ : ℕ}
    {A : Matrix (Fin ℓ) (Fin m) F} (hA : prob.AllReceiversCanDecode A) (i : Fin n) :
    (prob.decodableMessages A i).Nonempty := by
  obtain ⟨j, hj⟩ := hA i; exact ⟨j, prob.mem_decodableMessages_iff.mpr hj⟩
/-- **Method 2 Step b4** (line 409): the smallest preference rank $P_{i,j}$ among all messages `j`
that receiver `i` can decode from `A` (defaulting to `0` if none exist). -/
noncomputable def minDecodableRank {F : Type*} [Semiring F] {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin m) F) (i : Fin n) : ℝ :=
  if h : (prob.decodableMessages A i).Nonempty then
    (prob.decodableMessages A i).inf' h fun j ↦ prob.prefRank i j
  else 0
/-- **Method 2 Step c** (line 411): the overall satisfaction metric $s$ achieved by `A`. -/
noncomputable def method2Satisfaction {F : Type*} [Semiring F] {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin m) F) : ℝ := ∑ i : Fin n, prob.minDecodableRank A i
/-- If receiver `i` can decode `j` from `A`, then `prob.minDecodableRank A i ≤ prob.prefRank i j`.
-/
theorem minDecodableRank_le_of_canDecodeMessage {F : Type*} [Semiring F] {ℓ : ℕ}
    {A : Matrix (Fin ℓ) (Fin m) F} {i : Fin n} {j : Fin m}
    (hj : prob.CanDecodeMessage A i j) : prob.minDecodableRank A i ≤ prob.prefRank i j := by
  have hmem : j ∈ prob.decodableMessages A i := prob.mem_decodableMessages_iff.mpr hj
  have hne : (prob.decodableMessages A i).Nonempty := ⟨j, hmem⟩
  simp only [minDecodableRank, dite_eq_left hne]; exact inf'_le (fun k ↦ prob.prefRank i k) hmem
/-- For any decoding choice `D` decodable from `A`,
`prob.method2Satisfaction A ≤ prob.satisfactionMetric D` (Appendix D, line 719). -/
theorem method2Satisfaction_le_of_forall_canDecodeMessage {F : Type*} [Semiring F] {ℓ : ℕ}
    {A : Matrix (Fin ℓ) (Fin m) F} {D : Fin n → Fin m}
    (hD : ∀ i : Fin n, prob.CanDecodeMessage A i (D i)) :
    prob.method2Satisfaction A ≤ prob.satisfactionMetric D :=
  sum_le_sum fun i _ ↦ prob.minDecodableRank_le_of_canDecodeMessage (hD i)
/-- When every receiver can decode at least one message from `A`, there exists a decoding choice
`D` decodable from `A` whose satisfaction metric equals `prob.method2Satisfaction A`. -/
theorem exists_canDecodeMessage_satisfactionMetric_eq_method2Satisfaction
    {F : Type*} [Semiring F] {ℓ : ℕ} {A : Matrix (Fin ℓ) (Fin m) F}
    (hA : prob.AllReceiversCanDecode A) :
    ∃ D : Fin n → Fin m, (∀ i : Fin n, prob.CanDecodeMessage A i (D i)) ∧
      prob.satisfactionMetric D = prob.method2Satisfaction A := by
  have hex : ∀ i : Fin n, ∃ j : Fin m, prob.CanDecodeMessage A i j ∧
      prob.prefRank i j = prob.minDecodableRank A i := fun i ↦ by
    have hne := hA.decodableMessages_nonempty prob i
    obtain ⟨j, hj, hjeq⟩ := exists_mem_eq_inf' hne (fun k ↦ prob.prefRank i k)
    exact ⟨j, prob.mem_decodableMessages_iff.mp hj,
      by simp [minDecodableRank, dite_eq_left hne, hjeq]⟩
  choose D hDcan hDeq using hex; exact ⟨D, hDcan, sum_congr rfl fun i _ ↦ hDeq i⟩
/-- Encoding matrices with equal row spaces over a field `F` have the same
`AllReceiversCanDecode` predicate and the same `method2Satisfaction`. -/
theorem method2Satisfaction_eq_of_span_range_eq {F : Type*} [Field F] {ℓ₁ ℓ₂ : ℕ}
    {A : Matrix (Fin ℓ₁) (Fin m) F} {B : Matrix (Fin ℓ₂) (Fin m) F}
    (hspan : Submodule.span F (Set.range A) = Submodule.span F (Set.range B)) :
    (prob.AllReceiversCanDecode A ↔ prob.AllReceiversCanDecode B) ∧
      prob.method2Satisfaction A = prob.method2Satisfaction B := by
  have hdec : ∀ i : Fin n, prob.decodableMessages A i = prob.decodableMessages B i := fun i ↦ by
    ext j; simp [prob.canDecodeMessage_iff_of_span_range_eq hspan i j]
  refine ⟨forall_congr' fun i ↦ exists_congr fun j ↦
    prob.canDecodeMessage_iff_of_span_range_eq hspan i j,
    sum_congr rfl fun i _ ↦ by simp only [minDecodableRank, hdec i]⟩
/-- The collection $\mathcal{R}_2$ of pairs generated by **Method 2** (Section III-B.2, line 411).
-/
@[expose] def method2Region (F : Type*) [Field F] : Set (ℕ × ℝ) :=
  {p : ℕ × ℝ | ∃ A : Matrix (Fin m) (Fin m) F, A.IsReducedRowEchelon ∧
    prob.AllReceiversCanDecode A ∧ p = (numNonzeroRows A, prob.method2Satisfaction A)}
/-- **Appendix D, Step 1** (line 709): $\mathcal{R}_2 \subseteq \mathcal{R}$. -/
theorem method2Region_subset_feasibleRegion (F : Type*) [Field F] :
    prob.method2Region F ⊆ prob.feasibleRegion F := by
  rintro _ ⟨A, hA, hcan, rfl⟩
  let A' := takeRows A (numNonzeroRows A) (numNonzeroRows_le A)
  have hspan : Submodule.span F (Set.range A') = Submodule.span F (Set.range A) :=
    span_range_takeRows_numNonzeroRows hA.isRowEchelon
  obtain ⟨D, hD, hDs⟩ := prob.exists_canDecodeMessage_satisfactionMetric_eq_method2Satisfaction hcan
  have hD' : ∀ i : Fin n, prob.CanDecodeMessage A' i (D i) := fun i ↦
    (prob.canDecodeMessage_iff_of_span_range_eq hspan i (D i)).mpr (hD i)
  exact ⟨LinearPPICODCode.ofCanDecode prob A' D hD', hDs⟩
/-- **Appendix D, Step 2** (lines 710–721): $\mathcal{R}^* \subseteq \mathcal{R}_2$. -/
theorem paretoRegion_subset_method2Region (F : Type*) [Field F] :
    prob.paretoRegion F ⊆ prob.method2Region F := by
  classical
  rintro ⟨ℓ, s⟩ ⟨⟨C, hs⟩, hndom⟩; dsimp only at C hs; subst hs
  let L := List.ofFn C.A; let k := (TauCeti.rowReduce L).length
  let M : Matrix (Fin k) (Fin m) F := TauCeti.rowReduceMatrix L
  have hM : M.IsReducedRowEchelon := TauCeti.isReducedRowEchelon_rowReduceMatrix L
  have hM0 : ∀ r, M r ≠ 0 := fun r ↦ (TauCeti.isLeadingEntry_rowReduceMatrix L r).row_ne_zero
  have hkm : k ≤ m := PaperLib.Matrix.IsReducedRowEchelon.le_of_row_ne_zero hM hM0
  have hMspan : Submodule.span F (Set.range M) = Submodule.span F (Set.range C.A) := by
    have hr := TauCeti.range_row_rowReduceMatrix L
    rw [Matrix.row_def] at hr; rw [hr, TauCeti.span_rowReduce]
    congr 1; ext v; exact List.mem_ofFn' _ v
  have hkℓ : k ≤ ℓ := by
    rw [← PaperLib.Matrix.IsReducedRowEchelon.finrank_span_range hM hM0, hMspan]
    exact finrank_span_range_le C.A
  let A : Matrix (Fin m) (Fin m) F := padZeroRows M m
  have hA_rref : A.IsReducedRowEchelon := padZeroRows_isReducedRowEchelon hM
  have hA_num : numNonzeroRows A = k := numNonzeroRows_padZeroRows hM0 hkm
  have hA_span : Submodule.span F (Set.range A) = Submodule.span F (Set.range C.A) :=
    (span_range_padZeroRows M hkm).trans hMspan
  have hCA_can : ∀ i : Fin n, prob.CanDecodeMessage A i (C.decodeChoice i) := fun i ↦
    (prob.canDecodeMessage_iff_of_span_range_eq hA_span i (C.decodeChoice i)).mpr
      (C.canDecodeMessage prob i)
  have hA_all : prob.AllReceiversCanDecode A := fun i ↦ ⟨C.decodeChoice i, hCA_can i⟩
  have hs_le : prob.method2Satisfaction A ≤ prob.satisfactionMetric C.decodeChoice :=
    prob.method2Satisfaction_le_of_forall_canDecodeMessage hCA_can
  have hmem2 : (k, prob.method2Satisfaction A) ∈ prob.method2Region F :=
    ⟨A, hA_rref, hA_all, Prod.ext hA_num.symm rfl⟩
  have hnot_dom := hndom _ (prob.method2Region_subset_feasibleRegion F hmem2)
  have hk_eq : k = ℓ := le_antisymm hkℓ (not_lt.mp fun hlt ↦ hnot_dom ⟨hkℓ, hs_le, Or.inl hlt⟩)
  have hs_eq : prob.method2Satisfaction A = prob.satisfactionMetric C.decodeChoice :=
    le_antisymm hs_le (not_lt.mp fun hlt ↦ hnot_dom ⟨hkℓ, hs_le, Or.inr hlt⟩)
  simpa [hk_eq, hs_eq] using hmem2
/-- **Proposition 6** (, line 415; Appendix D
, lines 706–722): $\mathcal{R}_2^* = \mathcal{R}^*$. -/
theorem paretoBoundary_method2Region_eq_paretoRegion (F : Type*) [Field F] :
    paretoBoundary (prob.method2Region F) = prob.paretoRegion F :=
  prob.paretoBoundary_eq_paretoRegion_of_subset F
    (prob.paretoRegion_subset_method2Region F) (prob.method2Region_subset_feasibleRegion F)
end PPICODProblem

/-- Concrete `1`-receiver, `2`-message PPICOD problem with $H_1 = \emptyset$, $P_{1,1} = 1$, and
$P_{1,2} = 2$ witnessing that $\mathcal{R}_1 \neq \mathcal{R}_2$ in general (line 428). -/
@[expose] noncomputable def method1NeMethod2Problem : PPICODProblem 1 2 :=
  PPICODProblem.ofSideInfo (fun _ ↦ ∅) (fun _ ↦ by simp) (fun _ j ↦ if j = 0 then 1 else 2)
/-- **Remark on Method 1 vs. Method 2** (Section III-B.2, line 428):
$\mathcal{R}_1 \neq \mathcal{R}_2$ in general, witnessed by $(2, 1) \in \mathcal{R}_2 \setminus
\mathcal{R}_1$ for `method1NeMethod2Problem`. -/
theorem exists_method1Region_ne_method2Region (F : Type*) [Field F] :
    ∃ prob : PPICODProblem 1 2, prob.method1Region F ≠ prob.method2Region F := by
  refine ⟨method1NeMethod2Problem, fun h ↦ ?_⟩; let prob := method1NeMethod2Problem
  have h1 : ∀ p ∈ prob.method1Region F, p.1 ≤ 1 := by
    rintro _ ⟨D, rfl⟩
    let C : prob.LinearPPICODCode F 1 :=
      ⟨Matrix.of fun _ j ↦ if j = D.1 0 then 1 else 0, D.1, D.2, fun _ y _ ↦ y 0,
        fun i x ↦ by fin_cases i; simp [mulVec, dotProduct]⟩
    exact prob.minCodeLength_le_of_code C
  let I₂ : Matrix (Fin 2) (Fin 2) F := 1; have hI₂_rref : I₂.IsReducedRowEchelon :=
    { isRowEchelon := fun i₁ i₂ hlt j₂ hz ↦ by
        by_cases hi₂ : i₂ = j₂
        · subst hi₂; have := hz i₁ hlt; simp [I₂] at this
        · simp [I₂, Matrix.one_apply_ne hi₂]
      eq_one := fun i c hc ↦ by
        by_contra hne; have hic : i ≠ c := fun h ↦ hne (by subst h; simp [I₂])
        exact hc.2 (by simp [I₂, Matrix.one_apply_ne hic])
      eq_zero := fun i₁ i₂ c hlt hc ↦ by
        have hi₂c : i₂ = c := by_contra fun hne ↦ hc.2 (by simp [I₂, Matrix.one_apply_ne hne])
        subst hi₂c; exact Matrix.one_apply_ne hlt.ne }
  have hI₂_num : numNonzeroRows I₂ = 2 := by
    have h0 : ∀ i : Fin 2, I₂ i ≠ 0 := fun i h0 ↦
      one_ne_zero (α := F) (by simpa [I₂] using congr_fun h0 i)
    have := numNonzeroRows_padZeroRows h0 (le_refl 2)
    have hpad : padZeroRows I₂ 2 = I₂ := by
      ext i j; exact congr_fun (padZeroRows_row_of_lt I₂ i.2) j
    rwa [hpad] at this
  have hcan0 : ∀ j : Fin 2, prob.CanDecodeMessage I₂ 0 j := fun j ↦
    ⟨by simp [prob, method1NeMethod2Problem], fun y _ ↦ y j, fun x ↦ by simp [I₂]⟩
  have hI₂_all : prob.AllReceiversCanDecode I₂ := fun i ↦ ⟨0, by fin_cases i; exact hcan0 0⟩
  have hI₂_sat : prob.method2Satisfaction I₂ = 1 := by
    rw [PPICODProblem.method2Satisfaction, Fin.sum_univ_one]; apply le_antisymm
    · simpa [prob, method1NeMethod2Problem] using
        prob.minDecodableRank_le_of_canDecodeMessage (hcan0 0)
    · have hne := hI₂_all.decodableMessages_nonempty prob 0
      simp only [PPICODProblem.minDecodableRank, dite_eq_left hne, le_inf'_iff]; intro j _
      have hj : j ∉ (fun _ : Fin 1 ↦ (∅ : Finset (Fin 2))) 0 := notMem_empty j
      rw [show prob.prefRank 0 j = (if j = 0 then (1 : ℝ) else 2) from
        PPICODProblem.prefRank_ofSideInfo_of_notMem _ _ _ hj]
      split_ifs <;> norm_num
  have hmem2 : (2, (1 : ℝ)) ∈ prob.method2Region F :=
    ⟨I₂, hI₂_rref, hI₂_all, Prod.ext hI₂_num.symm hI₂_sat.symm⟩
  have hle := h1 (2, 1) (h.symm ▸ hmem2); omega

end Papers.arxiv_2305_06577
