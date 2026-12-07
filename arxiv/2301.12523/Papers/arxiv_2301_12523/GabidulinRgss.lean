module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ousmane Ndiaye, Peter Arnaud Kidoudou, and Hervé Tale Kalachi, "Generalized Subspace Subcodes in
the Rank Metric", arXiv:2301.12523 (v2), https://arxiv.org/abs/2301.12523. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_12523.GabidulinCode
public import Papers.arxiv_2301_12523.ShortenedExpanded
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Generalized Subspace Subcodes of Gabidulin Codes and Parent Codes

This module formalizes Section 4.2 (`\label{unique}`, Gabidulin--Loidreau
Corollary) and Section 5 of Ndiaye--Kidoudou--Kalachi (*Generalized
Subspace Subcodes in the Rank Metric*, `arXiv:2301.12523v2`):

1. **Parent Gabidulin codes**:
   - `parentParityCheckMat` and `parentGabidulinCode`: the $[s, s - d + 1, d]$-MRD Gabidulin code
     $\mathcal{B}_W = P_{\mathrm{RGSS}_W(\mathrm{Gab}_k(\mathbf{g}))}$ with parity-check matrix
     $T = (\beta_j^{[m - i + 1]})_{1 \le i \le d-1,\, 1 \le j \le s}$, its dimension,
     cardinality, minimum rank distance `d`, MRD property, and Gabidulin code structure
     (`isGabidulinCode_parentGabidulinCode`).
2. **Parent embedding, cardinality bounds, and minimum distance inequality**:
   - `coordMatOfSpan`, `coordMatOfSpan_eq_zero_of_ge`, `coordMatOfSpan_reconstruct_lt`,
     `rgssParentMap`, `rgssParentMapOnW`, and `rgssParentMapOnW_of_basisPrefix`: the zero-padded
     coordinate matrix $\mathbf{U} \in F^{s \times n}$ and injective, rank-preserving $F$-linear
     parent map $f_{\mathbf{b}}(c) = \mathbf{h} \mathbf{U}^T$ on $W = \prod_i V_i$ (Section 5
     Proposition, lines 654–667).
   - `rgssParentMap_mem_parentGabidulinCode`, `rgssParentMapOnW_mem_parentGabidulinCode`, and
     `exists_rgssParentMap_into_parentGabidulinCode` (Lemma `\ref{unique}`, lines 550–599):
     every codeword of $\mathrm{RGSS}_W(\mathrm{Gab}_k(\mathbf{g}))$ maps injectively and
     rank-preservingly into $\mathcal{B}_W$ whenever all coordinate subspaces $V_i$ lie in a common
     $s$-dimensional ambient subspace $\mathrm{span}_F(\beta_1, \dots, \beta_s)$.
   - `natCard_rgssCode_gabidulin_bounds`, `natCard_rgssCode_gabidulin_bounds_of_lt`,
     `natCard_rgssCode_gabidulin_bounds_of_nested`, and
     `natCard_rgssCode_gabidulin_bounds_of_ambient_sup` (Theorem `\ref{bounds}`, lines 601–612),
     `natCard_subspaceSubcode_gabidulin_bounds` / `natCard_subspaceSubcode_gabidulin_bounds_of_lt`
     (Gabidulin--Loidreau Corollary, lines 615–619), and the non-vacuity witness
     `exists_rgss_gabidulin_bounds_witness` over $\mathbb{F}_{16} / \mathbb{F}_2$: two-sided
     cardinality bounds
     $q^{\sum_i s_i - m(n - k)} \le |\mathrm{RGSS}_W(\mathrm{Gab}_k(\mathbf{g}))| \le
     q^{m(s - d + 1)}$.
   - `rankMinDist_parentGabidulinCode_le_rgssCode` (Section 5, line 671, repaired direction):
     $d_R(P_{\mathrm{RGSS}_W(\mathrm{Gab}_k(\mathbf{g}))}) \le
     d_R(\mathrm{RGSS}_W(\mathrm{Gab}_k(\mathbf{g})))$.

## Main declarations

* `parentParityCheckMat`, `parentGabidulinCode`, `finrank_parentGabidulinCode`,
  `natCard_parentGabidulinCode`, `rankMinDist_parentGabidulinCode`, `isMRD_parentGabidulinCode`,
  `isGabidulinCode_parentGabidulinCode`
* `coordMatOfSpan`, `coordMatOfSpan_eq_zero_of_ge`, `coordMatOfSpan_reconstruct_lt`,
  `rgssParentMap`, `rgssParentMap_injective`, `rankWeight_rgssParentMap`,
  `rgssParentMap_mem_parentGabidulinCode`, `rgssParentMapOnW`, `rgssParentMapOnW_injective`,
  `rankWeight_rgssParentMapOnW`, `rgssParentMapOnW_mem_parentGabidulinCode`,
  `rgssParentMapOnW_of_basisPrefix`, `exists_rgssParentMap_into_parentGabidulinCode`,
  `rankMinDist_parentGabidulinCode_le_rgssCode`
* `natCard_rgssCode_gabidulin_bounds`, `natCard_rgssCode_gabidulin_bounds_of_lt`,
  `natCard_rgssCode_gabidulin_bounds_of_nested`,
  `natCard_rgssCode_gabidulin_bounds_of_ambient_sup`, `natCard_subspaceSubcode_gabidulin_bounds`,
  `natCard_subspaceSubcode_gabidulin_bounds_of_lt`, `exists_rgss_gabidulin_bounds_witness`

## Source correspondence

* `Geralized_suspace_subcode.tex` (`arXiv:2301.12523v2`),
  Section 4.2 (`\label{unique}`, lines 547–619) and Section 5
  (`\label{sec:parent}`, lines 644–674).

## Formalization notes

* In Lemma `\ref{unique}` (lines 550–599) and Theorem `\ref{bounds}` (lines 601–612), the source
  assumes the coordinate subspaces $V_1, \dots, V_n$ embed into a common $s$-dimensional
  $F$-subspace ($s = \max_i \dim_F V_i$) as in Proposition `\ref{prop1}` and Section 5 (line 655),
  without stating that containment hypothesis in Theorem `\ref{bounds}`. Without it, the upper
  bound fails even under $\sum s_i - m(n - k) > 0$ (counterexample proved in
  `Papers/arxiv_2301_12523/ErrataCounterexamples.lean`).
* In Section 5 (line 671), the proof reverses the minimum-distance inequality between the parent
  code and the RGSS subcode; the true direction is proved here as
  `rankMinDist_parentGabidulinCode_le_rgssCode` (with a strict counterexample to the reversed
  direction in `Papers/arxiv_2301_12523/ErrataCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2301_12523

open scoped Matrix
open TauCeti

/-! ### 1. Parent Gabidulin Code and Its MRD Parameters -/

section ParentCode

variable (F : Type*) [Field F] [Fintype F] {L : Type*} [Field L] [Algebra F L]
  [FiniteDimensional F L]

/-- The `(d - 1) × s` parity-check matrix $T = (\beta_j^{[m - i + 1]})_{1 \le i \le d-1,\,
1 \le j \le s}$ of the parent Gabidulin code `parentGabidulinCode F β d` (indexed from `0` by
`i : Fin (d - 1)` so `m - (i + 1) + 1 = m - i`). -/
noncomputable def parentParityCheckMat {s : ℕ} (β : Fin s → L) (d : ℕ) :
    Matrix (Fin (d - 1)) (Fin s) L :=
  Matrix.of fun i j ↦ frobPow F (Module.finrank F L - i.val) (β j)

omit [FiniteDimensional F L] in
/-- Unfolding characterization of `parentParityCheckMat`. -/
lemma parentParityCheckMat_def {s : ℕ} (β : Fin s → L) (d : ℕ) :
    parentParityCheckMat F β d =
      Matrix.of fun i j ↦ frobPow F (Module.finrank F L - i.val) (β j) := by
  unfold parentParityCheckMat; rfl

omit [FiniteDimensional F L] in
/-- Entrywise formula for `parentParityCheckMat`. -/
@[simp, grind =]
lemma parentParityCheckMat_apply {s : ℕ} (β : Fin s → L) (d : ℕ) (i : Fin (d - 1)) (j : Fin s) :
    parentParityCheckMat F β d i j = frobPow F (Module.finrank F L - i.val) (β j) := by
  unfold parentParityCheckMat; rfl

/-- The **parent code** $\mathcal{B}_W = P_{\mathrm{RGSS}_W(\mathrm{Gab}_k(\mathbf{g}))} \le
(\mathrm{Fin}\,s \to L)$, defined as the kernel of `parentParityCheckMat F β d`. -/
noncomputable def parentGabidulinCode {s : ℕ} (β : Fin s → L) (d : ℕ) :
    TauCeti.LinearCode L (Fin s) :=
  LinearMap.ker (parentParityCheckMat F β d).mulVecLin

omit [FiniteDimensional F L] in
/-- Unfolding characterization of `parentGabidulinCode`. -/
lemma parentGabidulinCode_def {s : ℕ} (β : Fin s → L) (d : ℕ) :
    parentGabidulinCode F β d = LinearMap.ker (parentParityCheckMat F β d).mulVecLin := by
  unfold parentGabidulinCode; rfl

omit [FiniteDimensional F L] in
/-- `parentParityCheckMat F β d` is a parity-check matrix of `parentGabidulinCode F β d`. -/
theorem isParityCheckMatrix_parentParityCheckMat {s : ℕ} (β : Fin s → L) (d : ℕ) :
    (parentGabidulinCode F β d).IsParityCheckMatrix (parentParityCheckMat F β d) := by
  rw [LinearCode.isParityCheckMatrix_iff_mem]
  intro w
  rw [parentGabidulinCode_def, LinearMap.mem_ker]
  rfl

omit [FiniteDimensional F L] in
/-- Membership characterization for `parentGabidulinCode`. -/
@[simp, grind =]
theorem mem_parentGabidulinCode_iff {s : ℕ} {β : Fin s → L} {d : ℕ} {w : Fin s → L} :
    w ∈ parentGabidulinCode F β d ↔
      ∀ i : Fin (d - 1), ∑ j : Fin s, frobPow F (Module.finrank F L - i.val) (β j) * w j = 0 := by
  rw [parentGabidulinCode_def, LinearMap.mem_ker]
  constructor
  · intro hw i
    simpa [Matrix.mulVec, dotProduct] using congr_fun hw i
  · intro hw
    ext i
    simpa [Matrix.mulVec, dotProduct] using hw i

omit [FiniteDimensional F L] in
/-- For `2 ≤ d` and `d - 1 ≤ Module.finrank F L`, `parentGabidulinCode F β d` equals the Euclidean
dual of `gabidulinCode F γ (d - 1)` where $\gamma_j = \beta_j^{[m - (d - 2)]}$. -/
theorem parentGabidulinCode_eq_euclideanDual {s : ℕ} (β : Fin s → L) {d : ℕ}
    (hd2 : 2 ≤ d) (hdm : d - 1 ≤ Module.finrank F L) :
    parentGabidulinCode F β d =
      (gabidulinCode F (fun j ↦ frobPow F (Module.finrank F L - (d - 2)) (β j))
        (d - 1)).euclideanDual := by
  let γ : Fin s → L := fun j ↦ frobPow F (Module.finrank F L - (d - 2)) (β j)
  have hgen : (gabidulinCode F γ (d - 1)).IsGeneratorMatrix (gabidulinGenMat F γ (d - 1)) :=
    isGeneratorMatrix_gabidulinGenMat F γ (d - 1)
  have hdual_chk : LinearCode.IsParityCheckMatrix (gabidulinCode F γ (d - 1)).euclideanDual
      (gabidulinGenMat F γ (d - 1)) := by
    rw [LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual,
      Submodule.euclideanDual_euclideanDual]
    exact hgen
  ext w
  rw [mem_parentGabidulinCode_iff, LinearCode.isParityCheckMatrix_iff_mem.mp hdual_chk w]
  constructor
  · intro hw
    ext r
    let i : Fin (d - 1) := ⟨d - 2 - r.val, by omega⟩
    have hi := hw i
    have hexp : Module.finrank F L - (d - 2) + r.val = Module.finrank F L - i.val := by
      dsimp [i]; omega
    simp only [Matrix.mulVec, dotProduct, gabidulinGenMat_apply_eq_frobPow, Pi.zero_apply, γ]
    simpa only [← frobPow_add_comm, hexp] using hi
  · intro hw i
    let r : Fin (d - 1) := ⟨d - 2 - i.val, by omega⟩
    have hr := congr_fun hw r
    have hexp : Module.finrank F L - (d - 2) + r.val = Module.finrank F L - i.val := by
      dsimp [r]; omega
    simp only [Matrix.mulVec, dotProduct, gabidulinGenMat_apply_eq_frobPow, Pi.zero_apply, γ] at hr
    simpa only [← frobPow_add_comm, hexp] using hr

/-- The `L`-dimension of `parentGabidulinCode F β d` is `s - (d - 1)` (= `s - d + 1`) whenever
`1 ≤ d`, `d - 1 ≤ s`, and `β : Fin s → L` is `F`-linearly independent. -/
theorem finrank_parentGabidulinCode {s : ℕ} {β : Fin s → L} (hβ : LinearIndependent F β)
    {d : ℕ} (hd1 : 1 ≤ d) (hds : d - 1 ≤ s) :
    Module.finrank L (parentGabidulinCode F β d) = s - (d - 1) := by
  by_cases hd2 : 2 ≤ d
  · have hsm : s ≤ Module.finrank F L := by
      simpa [Fintype.card_fin] using hβ.fintype_card_le_finrank
    let γ : Fin s → L := fun j ↦ frobPow F (Module.finrank F L - (d - 2)) (β j)
    have hγ : LinearIndependent F γ := by
      let φ : L →ₗ[F] L :=
        { toFun := frobPow F (Module.finrank F L - (d - 2))
          map_add' := frobPow_add_val F _
          map_smul' := frobPow_smul_val F _ }
      exact hβ.map' φ (LinearMap.ker_eq_bot_of_injective (frobPow_injective F _))
    rw [parentGabidulinCode_eq_euclideanDual F β hd2 (by omega)]
    have hadd := Submodule.finrank_add_finrank_euclideanDual (gabidulinCode F γ (d - 1))
    rw [finrank_gabidulinCode F hγ (by simpa using hds), Fintype.card_fin] at hadd
    dsimp only [γ] at hadd
    omega
  · have hd_eq : d = 1 := by omega
    subst hd_eq
    have htop : parentGabidulinCode F β 1 = ⊤ := by
      ext w
      simp only [mem_parentGabidulinCode_iff, Submodule.mem_top, iff_true]
      intro i
      exact Fin.elim0 i
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega

/-- Cardinality of `parentGabidulinCode F β d`: `Nat.card F ^ (m * (s - (d - 1)))`. -/
theorem natCard_parentGabidulinCode {s : ℕ} {β : Fin s → L} (hβ : LinearIndependent F β)
    {d : ℕ} (hd1 : 1 ≤ d) (hds : d - 1 ≤ s) :
    Nat.card (parentGabidulinCode F β d) =
      Nat.card F ^ (Module.finrank F L * (s - (d - 1))) := by
  have hfinL : Finite L := Finite.of_equiv _ (Module.finBasis F L).equivFun.toEquiv.symm
  rw [Module.natCard_eq_pow_finrank (K := L) (V := parentGabidulinCode F β d),
    Module.natCard_eq_pow_finrank (K := F) (V := L), ← pow_mul,
    finrank_parentGabidulinCode F hβ hd1 hds]

/-- Minimum rank distance of `parentGabidulinCode F β d` is `d` for `2 ≤ d ≤ s`. -/
theorem rankMinDist_parentGabidulinCode {s : ℕ} {β : Fin s → L} (hβ : LinearIndependent F β)
    {d : ℕ} (hd2 : 2 ≤ d) (hds : d ≤ s) :
    RankMetric.rankMinDist F L (parentGabidulinCode F β d) = d := by
  classical
  have hdim := finrank_parentGabidulinCode F hβ (by omega : 1 ≤ d) (by omega : d - 1 ≤ s)
  have hne : parentGabidulinCode F β d ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdim; omega
  have hle := finrank_add_rankMinDist_le_card_add_one F hne
  rw [Fintype.card_fin] at hle
  have hge : d ≤ RankMetric.rankMinDist F L (parentGabidulinCode F β d) := by
    rw [← setRankMinDist_coe_linearCode, le_setRankMinDist_iff_rankWeight_submodule F L hne]
    intro w hw hw0
    by_contra hlt
    push Not at hlt
    let t := RankMetric.rankWeight F L w
    have ht_pos : 1 ≤ t := (RankMetric.rankWeight_pos_iff F).mpr hw0
    let Wspan := Submodule.span F (Set.range w)
    have hWdim : Module.finrank F Wspan = t := rfl
    let Bw : Module.Basis (Fin t) F Wspan :=
      (Module.finBasis F Wspan).reindex (Fintype.equivFinOfCardEq (by simp [hWdim]))
    let α : Fin t → L := fun a ↦ (Bw a).1
    have hα_li : LinearIndependent F α :=
      Bw.linearIndependent.map' Wspan.subtype (Submodule.ker_subtype Wspan)
    let M : Matrix (Fin t) (Fin s) F :=
      Matrix.of fun a j ↦ Bw.repr ⟨w j, Submodule.subset_span ⟨j, rfl⟩⟩ a
    have hw_decomp : ∀ j : Fin s, w j = ∑ a : Fin t, M a j • α a := fun j ↦ by
      have hrepr := Bw.sum_repr ⟨w j, Submodule.subset_span ⟨j, rfl⟩⟩
      have hval :
          ((∑ a : Fin t, Bw.repr ⟨w j, Submodule.subset_span ⟨j, rfl⟩⟩ a • Bw a : Wspan) : L) =
          w j := congrArg Subtype.val hrepr
      simpa only [M, α, Matrix.of_apply, Submodule.coe_sum, Submodule.coe_smul] using hval.symm
    let β' : Fin t → L := fun a ↦ ∑ j : Fin s, M a j • β j
    have hβ'_ne : β' ≠ 0 := by
      intro hβ'0
      have hM0 : M = 0 := by
        ext a j
        exact Fintype.linearIndependent_iff.mp hβ (fun j ↦ M a j) (congr_fun hβ'0 a) j
      apply hw0
      ext j
      rw [hw_decomp]
      simp [hM0]
    have hsm : s ≤ Module.finrank F L := by
      simpa [Fintype.card_fin] using hβ.fintype_card_le_finrank
    let G : Matrix (Fin t) (Fin t) L := gabidulinGenMat F α t
    have hG_orth : G *ᵥ β' = 0 := by
      ext ⟨i, hi⟩
      simp only [G, Matrix.mulVec, dotProduct, gabidulinGenMat_apply_eq_frobPow, Pi.zero_apply]
      have hwi := (mem_parentGabidulinCode_iff F).mp hw ⟨i, by omega⟩
      apply frobPow_injective F (Module.finrank F L - i)
      rw [frobPow_zero_val]
      have hdist : frobPow F (Module.finrank F L - i) (∑ a : Fin t, frobPow F i (α a) * β' a) =
          ∑ j : Fin s, frobPow F (Module.finrank F L - i) (β j) * w j := by
        have hterm1 : ∀ a : Fin t,
            frobPow F (Module.finrank F L - i) (frobPow F i (α a) * β' a) =
              α a * frobPow F (Module.finrank F L - i) (β' a) := fun a ↦ by
          rw [frobPow_mul_val, ← frobPow_add,
            show Module.finrank F L - i + i = Module.finrank F L by omega,
            frobPow_finrank_eq_self]
        have hsum1 : frobPow F (Module.finrank F L - i) (∑ a : Fin t, frobPow F i (α a) * β' a) =
            ∑ a : Fin t, α a * frobPow F (Module.finrank F L - i) (β' a) := by
          induction (Finset.univ : Finset (Fin t)) using Finset.induction_on with
          | empty => simp
          | @insert a S ha ih => simp [Finset.sum_insert ha, hterm1, ih]
        have hβ'pow : ∀ a : Fin t,
            frobPow F (Module.finrank F L - i) (β' a) =
              ∑ j : Fin s, M a j • frobPow F (Module.finrank F L - i) (β j) := fun a ↦ by
          dsimp only [β']
          induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
          | empty => simp
          | @insert j S hj ih => simp [Finset.sum_insert hj, ih]
        rw [hsum1]
        have hinner : ∀ a : Fin t,
            α a * frobPow F (Module.finrank F L - i) (β' a) =
              ∑ j : Fin s, M a j • (α a * frobPow F (Module.finrank F L - i) (β j)) := fun a ↦ by
          rw [hβ'pow a, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Algebra.smul_def]
          ring
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        calc ∑ x : Fin t, M x j • (α x * frobPow F (Module.finrank F L - i) (β j))
            = (∑ x : Fin t, M x j • α x) * frobPow F (Module.finrank F L - i) (β j) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                simp only [Algebra.smul_def]
                ring
          _ = w j * frobPow F (Module.finrank F L - i) (β j) := by rw [← hw_decomp j]
          _ = frobPow F (Module.finrank F L - i) (β j) * w j := mul_comm _ _
      rw [hdist, hwi]
    exact hβ'_ne ((FiniteField.mulVec_mooreMatrix_eq_zero_iff (K := F) (L := L) le_rfl hα_li β').mp
      hG_orth)
  omega

/-- `parentGabidulinCode F β d` is an `[s, s - d + 1, d]`-MRD code for `2 ≤ d ≤ s`. -/
theorem isMRD_parentGabidulinCode {s : ℕ} {β : Fin s → L} (hβ : LinearIndependent F β)
    {d : ℕ} (hd2 : 2 ≤ d) (hds : d ≤ s) :
    IsMRD F L (parentGabidulinCode F β d : Set (Fin s → L)) := by
  have hsm : s ≤ Module.finrank F L := by
    simpa [Fintype.card_fin] using hβ.fintype_card_le_finrank
  rw [isMRD_linear_iff_of_le (by simpa using hsm)]
  have hdim := finrank_parentGabidulinCode F hβ (by omega : 1 ≤ d) (by omega : d - 1 ≤ s)
  have hdist := rankMinDist_parentGabidulinCode F hβ hd2 hds
  have hne : parentGabidulinCode F β d ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdim; omega
  refine ⟨hne, ?_⟩
  rw [Fintype.card_fin]
  omega

/-- `parentGabidulinCode F β d` is a Gabidulin code of dimension `s - (d - 1)` for `2 ≤ d ≤ s`. -/
theorem isGabidulinCode_parentGabidulinCode {s : ℕ} {β : Fin s → L} (hβ : LinearIndependent F β)
    {d : ℕ} (hd2 : 2 ≤ d) (hds : d ≤ s) :
    RankMetric.IsGabidulinCode F (s - (d - 1)) (parentGabidulinCode F β d) := by
  have hfinL : Finite L := Finite.of_equiv _ (Module.finBasis F L).equivFun.toEquiv.symm
  have hsm : s ≤ Module.finrank F L := by
    simpa [Fintype.card_fin] using hβ.fintype_card_le_finrank
  let γ : Fin s → L := fun j ↦ frobPow F (Module.finrank F L - (d - 2)) (β j)
  have hγ : LinearIndependent F γ := by
    let φ : L →ₗ[F] L :=
      { toFun := frobPow F (Module.finrank F L - (d - 2))
        map_add' := frobPow_add_val F _
        map_smul' := frobPow_smul_val F _ }
    exact hβ.map' φ (LinearMap.ker_eq_bot_of_injective (frobPow_injective F _))
  rw [parentGabidulinCode_eq_euclideanDual F β hd2 (by omega)]
  have hgab : RankMetric.IsGabidulinCode F (d - 1) (gabidulinCode F γ (d - 1)) :=
    (RankMetric.isGabidulinCode_iff F).mpr
      ⟨by omega, by simpa [Fintype.card_fin] using (by omega : d - 1 ≤ s), γ,
        (RankMetric.rankWeight_eq_card_iff_linearIndependent F γ).mpr hγ, rfl⟩
  simpa [Fintype.card_fin] using hgab.euclideanDual F (by simpa using (by omega : d - 1 < s))

end ParentCode

/-! ### 2. Parent Embedding, Lemma `\ref{unique}`, Theorem `\ref{bounds}`, and Section 5 -/

section ParentEmbeddingAndBounds

variable {F L ι : Type*} [Field F] [Fintype F] [Field L] [Algebra F L] [FiniteDimensional F L]

/-- The `s × ι` coordinate matrix $\mathbf{U} \in F^{s \times n}$ of a word
`c ∈ Submodule.pi Set.univ fun _ : ι ↦ Submodule.span F (Set.range β)` with respect to an
`F`-linearly independent tuple `β : Fin s → L`. -/
noncomputable def coordMatOfSpan {s : ℕ} {β : Fin s → L} (hβ : LinearIndependent F β)
    (c : Submodule.pi Set.univ fun _ : ι ↦ Submodule.span F (Set.range β)) :
    Matrix (Fin s) ι F :=
  Matrix.of fun r l ↦ (Module.Basis.span hβ).repr ⟨c.1 l, Submodule.mem_pi.mp c.2 l trivial⟩ r

omit [Fintype F] [FiniteDimensional F L] in
/-- Reconstructing `c.1 l` from `coordMatOfSpan hβ c`: $c_l = \sum_r U_{r, l} \beta_r$. -/
lemma coordMatOfSpan_reconstruct {s : ℕ} {β : Fin s → L} (hβ : LinearIndependent F β)
    (c : Submodule.pi Set.univ fun _ : ι ↦ Submodule.span F (Set.range β)) (l : ι) :
    c.1 l = ∑ r : Fin s, coordMatOfSpan hβ c r l • β r := by
  have hrepr := (Module.Basis.span hβ).sum_repr ⟨c.1 l, Submodule.mem_pi.mp c.2 l trivial⟩
  have hval : ((∑ r : Fin s, (Module.Basis.span hβ).repr
      ⟨c.1 l, Submodule.mem_pi.mp c.2 l trivial⟩ r • Module.Basis.span hβ r :
      Submodule.span F (Set.range β)) : L) = c.1 l := congrArg Subtype.val hrepr
  simpa [coordMatOfSpan, Module.Basis.span_apply] using hval.symm

omit [Fintype F] [FiniteDimensional F L] in
/-- `coordMatOfSpan` vanishes iff `c = 0`. -/
lemma coordMatOfSpan_eq_zero_iff {s : ℕ} {β : Fin s → L} (hβ : LinearIndependent F β)
    (c : Submodule.pi Set.univ fun _ : ι ↦ Submodule.span F (Set.range β)) :
    coordMatOfSpan hβ c = 0 ↔ c = 0 := by
  constructor
  · intro h0
    apply Subtype.ext
    ext l
    rw [coordMatOfSpan_reconstruct hβ c l]
    simp [h0]
  · rintro rfl
    ext r l
    change (Module.Basis.span hβ).repr (0 : Submodule.span F (Set.range β)) r = 0
    simp

omit [Fintype F] [FiniteDimensional F L] in
/-- If each coordinate `c.1 l` lies in the prefix subspace
`V l = Submodule.span F (β '' {r : Fin s | r.val < s_i l})`, then the coordinate matrix
`coordMatOfSpan hβ c` is zero-padded at rows `s_i l ≤ r.val` (Section 5 Proposition, line 666). -/
lemma coordMatOfSpan_eq_zero_of_ge {s : ℕ} {β : Fin s → L} (hβ : LinearIndependent F β)
    {V : ι → Submodule F L} {s_i : ι → ℕ}
    (hV : ∀ l, V l = Submodule.span F (β '' {r : Fin s | r.val < s_i l}))
    (c : Submodule.pi Set.univ fun _ : ι ↦ Submodule.span F (Set.range β))
    (hc : ∀ l, c.1 l ∈ V l) {r : Fin s} {l : ι} (hr : s_i l ≤ r.val) :
    coordMatOfSpan hβ c r l = 0 := by
  let Vmax := Submodule.span F (Set.range β)
  let Bmax : Module.Basis (Fin s) F Vmax := Module.Basis.span hβ
  let S : Set (Fin s) := {r' : Fin s | r'.val < s_i l}
  have hmap : (Submodule.span F (Bmax '' S)).map Vmax.subtype = Submodule.span F (β '' S) := by
    rw [Submodule.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Submodule.coe_subtype]
    constructor
    · rintro ⟨_, ⟨r', hr', rfl⟩, rfl⟩
      exact ⟨r', hr', (congrArg Subtype.val (Module.Basis.span_apply hβ r')).symm⟩
    · rintro ⟨r', hr', rfl⟩
      exact ⟨Bmax r', ⟨r', hr', rfl⟩, congrArg Subtype.val (Module.Basis.span_apply hβ r')⟩
  have hcl_mem : (⟨c.1 l, Submodule.mem_pi.mp c.2 l trivial⟩ : Vmax) ∈
      Submodule.span F (Bmax '' S) := by
    have hmem : c.1 l ∈ (Submodule.span F (Bmax '' S)).map Vmax.subtype := by
      rw [hmap, ← hV l]
      exact hc l
    obtain ⟨y, hy, hy_eq⟩ := Submodule.mem_map.mp hmem
    have hceq : (⟨c.1 l, Submodule.mem_pi.mp c.2 l trivial⟩ : Vmax) = y :=
      Subtype.ext hy_eq.symm
    simpa only [hceq] using hy
  rw [Bmax.mem_span_image] at hcl_mem
  by_contra hnz
  have hr_mem : r ∈ (Bmax.repr ⟨c.1 l, Submodule.mem_pi.mp c.2 l trivial⟩).support :=
    Finsupp.mem_support_iff.mpr (by simpa [coordMatOfSpan, Bmax] using hnz)
  have hlt : r.val < s_i l := hcl_mem hr_mem
  omega

omit [Fintype F] [FiniteDimensional F L] in
/-- Truncated reconstruction of `c.1 l` when `∀ l, c.1 l ∈ V l` and
`V l = Submodule.span F (β '' {r : Fin s | r.val < s_i l})`:
$c_l = \sum_{r < s_l} U_{r, l} \beta_r$. -/
lemma coordMatOfSpan_reconstruct_lt {s : ℕ} {β : Fin s → L} (hβ : LinearIndependent F β)
    {V : ι → Submodule F L} {s_i : ι → ℕ}
    (hV : ∀ l, V l = Submodule.span F (β '' {r : Fin s | r.val < s_i l}))
    (c : Submodule.pi Set.univ fun _ : ι ↦ Submodule.span F (Set.range β))
    (hc : ∀ l, c.1 l ∈ V l) (l : ι) :
    c.1 l = ∑ r ∈ Finset.univ.filter (fun r : Fin s ↦ r.val < s_i l),
      coordMatOfSpan hβ c r l • β r := by
  rw [coordMatOfSpan_reconstruct hβ c l]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro r _ hr
  have hr_ge : s_i l ≤ r.val := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    omega
  rw [coordMatOfSpan_eq_zero_of_ge hβ hV c hc hr_ge, zero_smul]

omit [Fintype F] [FiniteDimensional F L] in
/-- Rank weight of `c` equals the matrix rank of `coordMatOfSpan hβ c`. -/
theorem rankWeight_eq_rank_coordMatOfSpan [Fintype ι] {s : ℕ} {β : Fin s → L}
    (hβ : LinearIndependent F β)
    (c : Submodule.pi Set.univ fun _ : ι ↦ Submodule.span F (Set.range β)) :
    RankMetric.rankWeight F L c.1 = (coordMatOfSpan hβ c).rank := by
  let Vmax := Submodule.span F (Set.range β)
  let Bmax : Module.Basis (Fin s) F Vmax := Module.Basis.span hβ
  let cV : ι → Vmax := fun l ↦ ⟨c.1 l, Submodule.mem_pi.mp c.2 l trivial⟩
  have hspan_map : (Submodule.span F (Set.range cV)).map Vmax.subtype =
      Submodule.span F (Set.range c.1) := by
    rw [Submodule.map_span]
    congr 1
    ext x
    simp [cV]
  have hcol : ∀ l : ι, (coordMatOfSpan hβ c).col l = Bmax.equivFun (cV l) := fun l ↦ by
    ext r
    simp [coordMatOfSpan, Bmax, Bmax.equivFun_apply, cV]
  have hrange : Set.range (coordMatOfSpan hβ c).col =
      Bmax.equivFun.toLinearMap '' Set.range cV := by
    ext v
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and, LinearEquiv.coe_coe]
    constructor <;> rintro ⟨l, rfl⟩ <;> exact ⟨l, by simp [hcol l]⟩
  rw [Matrix.rank_eq_finrank_span_cols, hrange, ← Submodule.map_span,
    LinearEquiv.finrank_map_eq Bmax.equivFun,
    (Submodule.equivMapOfInjective Vmax.subtype Subtype.val_injective _).finrank_eq,
    hspan_map, RankMetric.rankWeight_def, RankMetric.colSupport_def]

/-- The $F$-linear **parent map** $f_{\mathbf{b}}(c) = \mathbf{h} \mathbf{U}^T$ sending a word
$c \in \prod_{l} V_{\max}$ with coordinate matrix $\mathbf{U} = \mathrm{coordMatOfSpan}\,h\beta\,c$
to $r \mapsto \sum_{l \in \iota} U_{r, l} h_l \in \mathrm{Fin}\,s \to L$. -/
noncomputable def rgssParentMap [Fintype ι] {s : ℕ} {β : Fin s → L} (hβ : LinearIndependent F β)
    (h : ι → L) :
    (Submodule.pi Set.univ fun _ : ι ↦ Submodule.span F (Set.range β)) →ₗ[F] (Fin s → L) where
  toFun c r := ∑ l : ι, coordMatOfSpan hβ c r l • h l
  map_add' c₁ c₂ := by
    ext r
    have hadd : ∀ l : ι,
        (⟨(c₁ + c₂).1 l, Submodule.mem_pi.mp (c₁ + c₂).2 l trivial⟩ :
          Submodule.span F (Set.range β)) =
          ⟨c₁.1 l, Submodule.mem_pi.mp c₁.2 l trivial⟩ +
            ⟨c₂.1 l, Submodule.mem_pi.mp c₂.2 l trivial⟩ := fun _ ↦ rfl
    change ∑ l : ι, (Module.Basis.span hβ).repr
        ⟨(c₁ + c₂).1 l, Submodule.mem_pi.mp (c₁ + c₂).2 l trivial⟩ r • h l =
      (∑ l : ι, (Module.Basis.span hβ).repr
        ⟨c₁.1 l, Submodule.mem_pi.mp c₁.2 l trivial⟩ r • h l) +
      (∑ l : ι, (Module.Basis.span hβ).repr
        ⟨c₂.1 l, Submodule.mem_pi.mp c₂.2 l trivial⟩ r • h l)
    simp only [hadd, map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    ext r
    have hsmul : ∀ l : ι,
        (⟨(a • c).1 l, Submodule.mem_pi.mp (a • c).2 l trivial⟩ :
          Submodule.span F (Set.range β)) =
          a • ⟨c.1 l, Submodule.mem_pi.mp c.2 l trivial⟩ := fun _ ↦ rfl
    change ∑ l : ι, (Module.Basis.span hβ).repr
        ⟨(a • c).1 l, Submodule.mem_pi.mp (a • c).2 l trivial⟩ r • h l =
      a • ∑ l : ι, (Module.Basis.span hβ).repr
        ⟨c.1 l, Submodule.mem_pi.mp c.2 l trivial⟩ r • h l
    simp only [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

omit [Fintype F] [FiniteDimensional F L] in
/-- Evaluation formula for `rgssParentMap`. -/
@[simp]
lemma rgssParentMap_apply [Fintype ι] {s : ℕ} {β : Fin s → L} (hβ : LinearIndependent F β)
    (h : ι → L) (c : Submodule.pi Set.univ fun _ : ι ↦ Submodule.span F (Set.range β))
    (r : Fin s) :
    rgssParentMap hβ h c r = ∑ l : ι, coordMatOfSpan hβ c r l • h l := by
  unfold rgssParentMap; rfl

omit [Fintype F] [FiniteDimensional F L] in
/-- When `h : ι → L` is `F`-linearly independent, `rgssParentMap hβ h` is injective (Lemma
`\ref{unique}` and Section 5 Proposition). -/
theorem rgssParentMap_injective [Fintype ι] {s : ℕ} {β : Fin s → L} (hβ : LinearIndependent F β)
    {h : ι → L} (hh : LinearIndependent F h) :
    Function.Injective (rgssParentMap hβ h) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker] at hc
  have hU0 : coordMatOfSpan hβ c = 0 := by
    ext r l
    exact Fintype.linearIndependent_iff.mp hh (fun l ↦ coordMatOfSpan hβ c r l) (congr_fun hc r) l
  exact (coordMatOfSpan_eq_zero_iff hβ c).mp hU0

omit [Fintype F] [FiniteDimensional F L] in
/-- **Rank preservation (Section 5 Proposition)**: when `h : ι → L` is `F`-linearly independent,
`rgssParentMap hβ h` preserves the rank weight of every word:
`RankMetric.rankWeight F L (rgssParentMap hβ h c) = RankMetric.rankWeight F L c.1`. -/
theorem rankWeight_rgssParentMap [Fintype ι] {s : ℕ} {β : Fin s → L} (hβ : LinearIndependent F β)
    {h : ι → L} (hh : LinearIndependent F h)
    (c : Submodule.pi Set.univ fun _ : ι ↦ Submodule.span F (Set.range β)) :
    RankMetric.rankWeight F L (rgssParentMap hβ h c) = RankMetric.rankWeight F L c.1 := by
  let Hspan := Submodule.span F (Set.range h)
  let Bh : Module.Basis ι F Hspan := Module.Basis.span hh
  let yH : Fin s → Hspan := fun r ↦ ⟨rgssParentMap hβ h c r,
    Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)⟩
  have hspan_map : (Submodule.span F (Set.range yH)).map Hspan.subtype =
      Submodule.span F (Set.range (rgssParentMap hβ h c)) := by
    rw [Submodule.map_span]
    congr 1
    ext x
    simp [yH]
  have hcol : ∀ r : Fin s, (coordMatOfSpan hβ c)ᵀ.col r = Bh.equivFun (yH r) := fun r ↦ by
    ext l
    have hrepr := Bh.repr_sum_self (fun l' ↦ coordMatOfSpan hβ c r l')
    have hy : yH r = ∑ l' : ι, coordMatOfSpan hβ c r l' • Bh l' := by
      apply Subtype.ext
      simp only [yH, Bh, rgssParentMap_apply, Submodule.coe_sum, Submodule.coe_smul]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      rw [Module.Basis.span_apply]
    simp only [Matrix.col_apply, Matrix.transpose_apply, Bh.equivFun_apply, hy]
    exact (congr_fun hrepr l).symm
  have hrange : Set.range (coordMatOfSpan hβ c)ᵀ.col =
      Bh.equivFun.toLinearMap '' Set.range yH := by
    ext v
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and, LinearEquiv.coe_coe]
    constructor <;> rintro ⟨r, rfl⟩ <;> exact ⟨r, by simp [hcol r]⟩
  rw [rankWeight_eq_rank_coordMatOfSpan hβ c, ← Matrix.rank_transpose,
    Matrix.rank_eq_finrank_span_cols, hrange, ← Submodule.map_span,
    LinearEquiv.finrank_map_eq Bh.equivFun,
    (Submodule.equivMapOfInjective Hspan.subtype Subtype.val_injective _).finrank_eq,
    hspan_map, RankMetric.rankWeight_def, RankMetric.colSupport_def]

/-- **Lemma `\ref{unique}` & Section 5 inclusion**: if `V l ≤ Submodule.span F (Set.range β)` for
all `l` and `gabidulinGenMat F h (n - k)` is a parity-check matrix of `gabidulinCode F g k`, then
`rgssParentMap hβ h` maps every codeword of `rgssCode (gabidulinCode F g k) V` into
`parentGabidulinCode F β (n - k + 1)`. -/
theorem rgssParentMap_mem_parentGabidulinCode {n : ℕ}
    {g h : Fin n → L} {k : ℕ}
    (hdm : n - k ≤ Module.finrank F L)
    (hH : (gabidulinCode F g k).IsParityCheckMatrix (gabidulinGenMat F h (n - k)))
    {s : ℕ} {β : Fin s → L} (hβ : LinearIndependent F β)
    {V : Fin n → Submodule F L} (hV : ∀ l, V l ≤ Submodule.span F (Set.range β))
    {c : Fin n → L} (hc : c ∈ rgssCode (gabidulinCode F g k) V) :
    rgssParentMap hβ h ⟨c, Submodule.mem_pi.mpr fun l _ ↦ hV l ((mem_rgssCode_iff.mp hc).2 l)⟩ ∈
      parentGabidulinCode F β (n - k + 1) := by
  classical
  let c' : Submodule.pi Set.univ fun _ : Fin n ↦ Submodule.span F (Set.range β) :=
    ⟨c, Submodule.mem_pi.mpr fun l _ ↦ hV l ((mem_rgssCode_iff.mp hc).2 l)⟩
  change rgssParentMap hβ h c' ∈ _
  generalize hw : rgssParentMap hβ h c' = w
  rw [mem_parentGabidulinCode_iff]
  intro i
  have hi_lt : i.val < n - k := by
    have hi := i.isLt
    omega
  have hc_orth : ∑ l : Fin n, frobPow F i.val (h l) * c l = 0 := by
    have hmul := (LinearCode.isParityCheckMatrix_iff_mem.mp hH c).mp (mem_rgssCode_iff.mp hc).1
    have hrow := congr_fun hmul ⟨i.val, hi_lt⟩
    simp only [Matrix.mulVec, dotProduct, gabidulinGenMat_apply_eq_frobPow, Pi.zero_apply] at hrow
    exact hrow
  have hsum_swap : ∑ r : Fin s, β r * frobPow F i.val (w r) = 0 := by
    have hwi : ∀ r : Fin s,
        frobPow F i.val (w r) = ∑ l : Fin n, coordMatOfSpan hβ c' r l • frobPow F i.val (h l) := by
      intro r
      rw [← hw, rgssParentMap_apply]
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert l S hl ih => simp [Finset.sum_insert hl, ih]
    calc ∑ r : Fin s, β r * frobPow F i.val (w r)
        = ∑ r : Fin s, β r * ∑ l : Fin n, coordMatOfSpan hβ c' r l • frobPow F i.val (h l) := by
            simp_rw [hwi]
      _ = ∑ l : Fin n, frobPow F i.val (h l) * ∑ r : Fin s, coordMatOfSpan hβ c' r l • β r := by
            simp_rw [Finset.mul_sum, Algebra.smul_def]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
            ring
      _ = ∑ l : Fin n, frobPow F i.val (h l) * c l := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [← coordMatOfSpan_reconstruct hβ c' l]
      _ = 0 := hc_orth
  apply frobPow_injective F (Module.finrank F L - i.val)
  have hdist :
      frobPow F (Module.finrank F L - i.val) (∑ r : Fin s, β r * frobPow F i.val (w r)) =
        ∑ r : Fin s, frobPow F (Module.finrank F L - i.val) (β r) * w r := by
    have hterm : ∀ r : Fin s,
        frobPow F (Module.finrank F L - i.val) (β r * frobPow F i.val (w r)) =
          frobPow F (Module.finrank F L - i.val) (β r) * w r := fun r ↦ by
      rw [frobPow_mul_val, ← frobPow_add,
        show Module.finrank F L - i.val + i.val = Module.finrank F L by omega,
        frobPow_finrank_eq_self]
    induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
    | empty => simp
    | @insert r S hr ih => simp [Finset.sum_insert hr, hterm, ih]
  simp [← hdist, hsum_swap]

/-- The $F$-linear **parent map on $W = \prod_{l} V_l$** (Section 5 Proposition, lines 655–666),
restricting `rgssParentMap hβ h` directly to `Submodule.pi Set.univ V` whenever
`∀ l, V l ≤ Submodule.span F (Set.range β)`. -/
noncomputable def rgssParentMapOnW [Fintype ι] {s : ℕ} {β : Fin s → L}
    (hβ : LinearIndependent F β) (h : ι → L) {V : ι → Submodule F L}
    (hV : ∀ l, V l ≤ Submodule.span F (Set.range β)) :
    (Submodule.pi Set.univ V) →ₗ[F] (Fin s → L) :=
  (rgssParentMap hβ h).comp (Submodule.inclusion (Submodule.pi_mono fun l _ ↦ hV l))

omit [Fintype F] [FiniteDimensional F L] in
/-- Evaluation formula for `rgssParentMapOnW`. -/
@[simp]
lemma rgssParentMapOnW_apply [Fintype ι] {s : ℕ} {β : Fin s → L} (hβ : LinearIndependent F β)
    (h : ι → L) {V : ι → Submodule F L} (hV : ∀ l, V l ≤ Submodule.span F (Set.range β))
    (c : Submodule.pi Set.univ V) :
    rgssParentMapOnW hβ h hV c =
      rgssParentMap hβ h
        ⟨c.1, Submodule.mem_pi.mpr fun l _ ↦ hV l (Submodule.mem_pi.mp c.2 l trivial)⟩ := by
  unfold rgssParentMapOnW; rfl

omit [Fintype F] [FiniteDimensional F L] in
/-- When `h : ι → L` is `F`-linearly independent, `rgssParentMapOnW hβ h hV` is injective
(Section 5 Proposition, lines 655–666). -/
theorem rgssParentMapOnW_injective [Fintype ι] {s : ℕ} {β : Fin s → L}
    (hβ : LinearIndependent F β) {h : ι → L} (hh : LinearIndependent F h)
    {V : ι → Submodule F L} (hV : ∀ l, V l ≤ Submodule.span F (Set.range β)) :
    Function.Injective (rgssParentMapOnW hβ h hV) := by
  intro c₁ c₂ h12
  rw [rgssParentMapOnW_apply, rgssParentMapOnW_apply] at h12
  exact Subtype.ext (congrArg
    (fun z : Submodule.pi Set.univ fun _ : ι ↦ Submodule.span F (Set.range β) ↦ z.1)
    (rgssParentMap_injective hβ hh h12))

omit [Fintype F] [FiniteDimensional F L] in
/-- **Rank preservation on $W$ (Section 5 Proposition, lines 655–666)**: when `h : ι → L` is
`F`-linearly independent, `rgssParentMapOnW hβ h hV` preserves the rank weight of every word in
`W = Submodule.pi Set.univ V`. -/
theorem rankWeight_rgssParentMapOnW [Fintype ι] {s : ℕ} {β : Fin s → L}
    (hβ : LinearIndependent F β) {h : ι → L} (hh : LinearIndependent F h)
    {V : ι → Submodule F L} (hV : ∀ l, V l ≤ Submodule.span F (Set.range β))
    (c : Submodule.pi Set.univ V) :
    RankMetric.rankWeight F L (rgssParentMapOnW hβ h hV c) = RankMetric.rankWeight F L c.1 := by
  rw [rgssParentMapOnW_apply]
  exact rankWeight_rgssParentMap hβ hh
    ⟨c.1, Submodule.mem_pi.mpr fun l _ ↦ hV l (Submodule.mem_pi.mp c.2 l trivial)⟩

/-- **Section 5 inclusion on $W$**: if `V l ≤ Submodule.span F (Set.range β)` for all `l` and
`gabidulinGenMat F h (n - k)` is a parity-check matrix of `gabidulinCode F g k`, then
`rgssParentMapOnW hβ h hV` maps every codeword of `rgssCode (gabidulinCode F g k) V` into
`parentGabidulinCode F β (n - k + 1)`. -/
theorem rgssParentMapOnW_mem_parentGabidulinCode {n : ℕ}
    {g h : Fin n → L} {k : ℕ}
    (hdm : n - k ≤ Module.finrank F L)
    (hH : (gabidulinCode F g k).IsParityCheckMatrix (gabidulinGenMat F h (n - k)))
    {s : ℕ} {β : Fin s → L} (hβ : LinearIndependent F β)
    {V : Fin n → Submodule F L} (hV : ∀ l, V l ≤ Submodule.span F (Set.range β))
    {c : Fin n → L} (hc : c ∈ rgssCode (gabidulinCode F g k) V) :
    rgssParentMapOnW hβ h hV
        ⟨c, Submodule.mem_pi.mpr fun l _ ↦ (mem_rgssCode_iff.mp hc).2 l⟩ ∈
      parentGabidulinCode F β (n - k + 1) := by
  rw [rgssParentMapOnW_apply]
  exact rgssParentMap_mem_parentGabidulinCode hdm hH hβ hV hc

/-- **Section 5 Proposition (inclusion-chain prefix-basis form)**: for subspaces
`V l = Submodule.span F (β '' {r : Fin s | r.val < s_i l})` (`∀ l, s_i l ≤ s`) spanned by
prefixes of an `F`-linearly independent tuple `β : Fin s → L`, the parent map
`rgssParentMapOnW` on $W = \prod_l V_l$ is injective and rank-preserving, the coordinate matrix
`coordMatOfSpan` is zero-padded for `s_i l ≤ r.val`, every image of
`rgssCode (gabidulinCode F g k) V` lies in `parentGabidulinCode F β (n - k + 1)`, and
`Module.finrank F (V l) = s_i l` for all `l`. -/
theorem rgssParentMapOnW_of_basisPrefix {n : ℕ}
    {g h : Fin n → L} {k : ℕ}
    (hdm : n - k ≤ Module.finrank F L)
    (hh : LinearIndependent F h)
    (hH : (gabidulinCode F g k).IsParityCheckMatrix (gabidulinGenMat F h (n - k)))
    {s : ℕ} {β : Fin s → L} (hβ : LinearIndependent F β)
    {V : Fin n → Submodule F L} {s_i : Fin n → ℕ} (hs : ∀ l, s_i l ≤ s)
    (hV : ∀ l, V l = Submodule.span F (β '' {r : Fin s | r.val < s_i l})) :
    Function.Injective
        (rgssParentMapOnW hβ h fun l ↦
          (hV l).le.trans (Submodule.span_mono (Set.image_subset_range _ _))) ∧
    (∀ c : Submodule.pi Set.univ V,
      RankMetric.rankWeight F L
          (rgssParentMapOnW hβ h
            (fun l ↦ (hV l).le.trans (Submodule.span_mono (Set.image_subset_range _ _))) c) =
        RankMetric.rankWeight F L c.1) ∧
    (∀ (c : Submodule.pi Set.univ V) (r : Fin s) (l : Fin n), s_i l ≤ r.val →
      coordMatOfSpan hβ
        ⟨c.1, Submodule.mem_pi.mpr fun l' _ ↦
          (hV l').le.trans (Submodule.span_mono (Set.image_subset_range _ _))
            (Submodule.mem_pi.mp c.2 l' trivial)⟩
        r l = 0) ∧
    (∀ c (hc : c ∈ rgssCode (gabidulinCode F g k) V),
      rgssParentMapOnW hβ h
          (fun l ↦ (hV l).le.trans (Submodule.span_mono (Set.image_subset_range _ _)))
          ⟨c, Submodule.mem_pi.mpr fun l _ ↦ (mem_rgssCode_iff.mp hc).2 l⟩ ∈
        parentGabidulinCode F β (n - k + 1)) ∧
    (∀ l, Module.finrank F (V l) = s_i l) := by
  have hV_sub : ∀ l, V l ≤ Submodule.span F (Set.range β) :=
    fun l ↦ (hV l).le.trans (Submodule.span_mono (Set.image_subset_range _ _))
  refine ⟨rgssParentMapOnW_injective hβ hh hV_sub, rankWeight_rgssParentMapOnW hβ hh hV_sub,
    ?_, ?_, ?_⟩
  · intro c r l hr
    exact coordMatOfSpan_eq_zero_of_ge hβ hV
      ⟨c.1, Submodule.mem_pi.mpr fun l' _ ↦ hV_sub l' (Submodule.mem_pi.mp c.2 l' trivial)⟩
      (fun l' ↦ Submodule.mem_pi.mp c.2 l' trivial) hr
  · intro c hc
    exact rgssParentMapOnW_mem_parentGabidulinCode hdm hH hβ hV_sub hc
  · intro l
    let S : Finset (Fin s) := Finset.univ.filter (fun r : Fin s ↦ r.val < s_i l)
    have hset : β '' {r : Fin s | r.val < s_i l} = Set.range (fun r : S ↦ β r.1) := by
      ext x
      simp [S]
    have hli : LinearIndependent F (fun r : S ↦ β r.1) :=
      hβ.comp Subtype.val Subtype.val_injective
    rw [hV l, hset, finrank_span_eq_card hli, Fintype.card_coe]
    refine (Finset.card_bij (fun r _ ↦ r.val) ?_ ?_ ?_).trans (Finset.card_range (s_i l))
    · intro r hr
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro r hr
      have hlt : r < s := lt_of_lt_of_le (Finset.mem_range.mp hr) (hs l)
      exact ⟨⟨r, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩

/-- **Lemma `\ref{unique}` (existential parent-code embedding)**: for any `[n, k]`-Gabidulin
code `gabidulinCode F g k` (`1 ≤ k < n`) and coordinate subspaces `V l ≤ span_F(β)`, there
exists an injective, rank-preserving $F$-linear map from `rgssCode (gabidulinCode F g k) V` into
`parentGabidulinCode F β (n - k + 1)`, without fixing a dual parity-check vector `h` in advance.
-/
theorem exists_rgssParentMap_into_parentGabidulinCode {n : ℕ}
    {g : Fin n → L} (hg : LinearIndependent F g) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {s : ℕ} {β : Fin s → L} (hβ : LinearIndependent F β)
    {V : Fin n → Submodule F L} (hV : ∀ l, V l ≤ Submodule.span F (Set.range β)) :
    ∃ f : rgssCode (gabidulinCode F g k) V →ₗ[F] parentGabidulinCode F β (n - k + 1),
      Function.Injective f ∧
      ∀ c, RankMetric.rankWeight F L (f c : Fin s → L) = RankMetric.rankWeight F L c.1 := by
  have hnm : n ≤ Module.finrank F L := by
    simpa [Fintype.card_fin] using hg.fintype_card_le_finrank
  obtain ⟨h, hh_li, _, hH⟩ := exists_gabidulin_parityCheckMat F hg hk1 hkn
  let toW : rgssCode (gabidulinCode F g k) V → Submodule.pi Set.univ V := fun c ↦
    ⟨c.1, Submodule.mem_pi.mpr fun l _ ↦ (mem_rgssCode_iff.mp c.2).2 l⟩
  let f : rgssCode (gabidulinCode F g k) V →ₗ[F] parentGabidulinCode F β (n - k + 1) :=
    { toFun := fun c ↦
        ⟨rgssParentMapOnW hβ h hV (toW c),
          rgssParentMapOnW_mem_parentGabidulinCode (by omega) hH hβ hV c.2⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext <| by
        simpa [toW] using map_add (rgssParentMapOnW hβ h hV) (toW c₁) (toW c₂)
      map_smul' := fun a c ↦ Subtype.ext <| by
        simpa [toW] using map_smul (rgssParentMapOnW hβ h hV) a (toW c) }
  refine ⟨f, ?_, ?_⟩
  · intro c₁ c₂ h12
    have hval : rgssParentMapOnW hβ h hV (toW c₁) = rgssParentMapOnW hβ h hV (toW c₂) :=
      congrArg Subtype.val h12
    exact Subtype.ext (congrArg (fun z : Submodule.pi Set.univ V ↦ z.1)
      (rgssParentMapOnW_injective hβ hh_li hV hval))
  · intro c
    exact rankWeight_rgssParentMapOnW hβ hh_li hV (toW c)

/-- **Theorem `\ref{bounds}` (general form)**: cardinality lower and upper bounds for an RGSS code
of a Gabidulin code $\mathrm{Gab}_k(\mathbf{g})$ when the coordinate subspaces $V_l$ embed into a
common $s$-dimensional ambient subspace $\mathrm{span}_F(\beta_1, \dots, \beta_s)$ with
$d - 1 = n - k \le s$. -/
theorem natCard_rgssCode_gabidulin_bounds {n : ℕ}
    {g : Fin n → L} (hg : LinearIndependent F g) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {s : ℕ} {β : Fin s → L} (hβ : LinearIndependent F β) (hds : n - k ≤ s)
    {V : Fin n → Submodule F L} (hV : ∀ l, V l ≤ Submodule.span F (Set.range β)) :
    Nat.card F ^ ((∑ l, Module.finrank F (V l)) - Module.finrank F L * (n - k)) ≤
      Nat.card (rgssCode (gabidulinCode F g k) V) ∧
    Nat.card (rgssCode (gabidulinCode F g k) V) ≤
      Nat.card F ^ (Module.finrank F L * (s - (n - k))) := by
  have hnm : n ≤ Module.finrank F L := by simpa [Fintype.card_fin] using hg.fintype_card_le_finrank
  have hfinL : Finite L := Finite.of_equiv _ (Module.finBasis F L).equivFun.toEquiv.symm
  have : Finite (Fin s → L) := Pi.finite
  refine ⟨?_, ?_⟩
  · have hlow := pow_sum_finrank_sub_le_natCard_rgssCode (gabidulinCode F g k) V
    rw [finrank_gabidulinCode F hg (by simpa using hkn.le), Fintype.card_fin] at hlow
    exact hlow
  · obtain ⟨h, hh_li, _, hH⟩ := exists_gabidulin_parityCheckMat F hg hk1 hkn
    let emb : rgssCode (gabidulinCode F g k) V → parentGabidulinCode F β (n - k + 1) := fun c ↦
      ⟨rgssParentMap hβ h
          ⟨c.1, Submodule.mem_pi.mpr fun l _ ↦ hV l ((mem_rgssCode_iff.mp c.2).2 l)⟩,
        rgssParentMap_mem_parentGabidulinCode (by omega) hH hβ hV c.2⟩
    have hemb_inj : Function.Injective emb := by
      intro c₁ c₂ h12
      have hval : rgssParentMap hβ h
          ⟨c₁.1, Submodule.mem_pi.mpr fun l _ ↦ hV l ((mem_rgssCode_iff.mp c₁.2).2 l)⟩ =
          rgssParentMap hβ h
          ⟨c₂.1, Submodule.mem_pi.mpr fun l _ ↦ hV l ((mem_rgssCode_iff.mp c₂.2).2 l)⟩ :=
        congrArg Subtype.val h12
      exact Subtype.ext (congrArg
        (fun z : Submodule.pi Set.univ fun _ : Fin n ↦ Submodule.span F (Set.range β) ↦ z.1)
        (rgssParentMap_injective hβ hh_li hval))
    calc Nat.card (rgssCode (gabidulinCode F g k) V)
        ≤ Nat.card (parentGabidulinCode F β (n - k + 1)) :=
          Nat.card_le_card_of_injective emb hemb_inj
      _ = Nat.card F ^ (Module.finrank F L * (s - (n - k))) := by
          simpa using natCard_parentGabidulinCode F hβ (by omega : 1 ≤ n - k + 1)
            (by simpa using hds)

/-- **Theorem `\ref{bounds}` (paper hypothesis form)**: under the paper's positivity hypothesis
`Module.finrank F L * (n - k) < ∑ l, Module.finrank F (V l)` and common ambient containment
`∀ l, V l ≤ Submodule.span F (Set.range β)`, the side condition `n - k < s` (hence `d ≤ s`) holds
automatically and both cardinality bounds follow. -/
theorem natCard_rgssCode_gabidulin_bounds_of_lt {n : ℕ}
    {g : Fin n → L} (hg : LinearIndependent F g) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {s : ℕ} {β : Fin s → L} (hβ : LinearIndependent F β)
    {V : Fin n → Submodule F L} (hV : ∀ l, V l ≤ Submodule.span F (Set.range β))
    (hpos : Module.finrank F L * (n - k) < ∑ l, Module.finrank F (V l)) :
    Nat.card F ^ ((∑ l, Module.finrank F (V l)) - Module.finrank F L * (n - k)) ≤
      Nat.card (rgssCode (gabidulinCode F g k) V) ∧
    Nat.card (rgssCode (gabidulinCode F g k) V) ≤
      Nat.card F ^ (Module.finrank F L * (s - (n - k))) := by
  have hnm : n ≤ Module.finrank F L := by simpa [Fintype.card_fin] using hg.fintype_card_le_finrank
  have hsum_le : ∑ l : Fin n, Module.finrank F (V l) ≤ n * s := by
    calc ∑ l : Fin n, Module.finrank F (V l)
        ≤ ∑ _ : Fin n, s := Finset.sum_le_sum fun l _ ↦ by
          calc Module.finrank F (V l)
              ≤ Module.finrank F (Submodule.span F (Set.range β)) := Submodule.finrank_mono (hV l)
            _ = s := by simpa [Fintype.card_fin] using finrank_span_eq_card hβ
      _ = n * s := by simp
  have hns_le : n * s ≤ Module.finrank F L * s := Nat.mul_le_mul_right s hnm
  have hds : n - k ≤ s := by
    have hlt : Module.finrank F L * (n - k) < Module.finrank F L * s :=
      lt_of_lt_of_le hpos (hsum_le.trans hns_le)
    exact (Nat.lt_of_mul_lt_mul_left hlt).le
  exact natCard_rgssCode_gabidulin_bounds hg hk1 hkn hβ hds hV

/-- **Theorem `\ref{bounds}` (nested / common-maximum subspace form)**: if there is a largest
subspace `V l₀` containing every `V l` and `m * (n - k) < ∑ l, s_l`, then
`q ^ (∑ s_l - m * (n - k)) ≤ |RGSS_W(Gab_k(g))| ≤ q ^ (m * (max_l s_l - d + 1))` where
`d = RankMetric.rankMinDist F L (gabidulinCode F g k) = n - k + 1`. -/
theorem natCard_rgssCode_gabidulin_bounds_of_nested {n : ℕ}
    {g : Fin n → L} (hg : LinearIndependent F g) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {V : Fin n → Submodule F L} (hmax : ∃ l₀ : Fin n, ∀ l, V l ≤ V l₀)
    (hpos : Module.finrank F L * (n - k) < ∑ l, Module.finrank F (V l)) :
    Nat.card F ^ ((∑ l, Module.finrank F (V l)) - Module.finrank F L * (n - k)) ≤
      Nat.card (rgssCode (gabidulinCode F g k) V) ∧
    Nat.card (rgssCode (gabidulinCode F g k) V) ≤
      Nat.card F ^ (Module.finrank F L *
        (Finset.univ.sup (fun l ↦ Module.finrank F (V l)) -
          RankMetric.rankMinDist F L (gabidulinCode F g k) + 1)) := by
  obtain ⟨l₀, hl₀⟩ := hmax
  let s := Module.finrank F (V l₀)
  let Bv : Module.Basis (Fin s) F (V l₀) :=
    (Module.finBasis F (V l₀)).reindex (Fintype.equivFinOfCardEq (by simp [s]))
  let β : Fin s → L := fun r ↦ (Bv r).1
  have hβ : LinearIndependent F β :=
    Bv.linearIndependent.map' (V l₀).subtype (Submodule.ker_subtype (V l₀))
  have hspan : Submodule.span F (Set.range β) = V l₀ := by
    have hmap :
        (Submodule.span F (Set.range Bv)).map (V l₀).subtype = Submodule.span F (Set.range β) := by
      rw [Submodule.map_span]
      congr 1
      ext x
      simp [β]
    rw [Bv.span_eq, Submodule.map_top, Submodule.range_subtype] at hmap
    exact hmap.symm
  have hsup : Finset.univ.sup (fun l ↦ Module.finrank F (V l)) = s := by
    apply le_antisymm
    · exact Finset.sup_le fun l _ ↦ Submodule.finrank_mono (hl₀ l)
    · exact Finset.le_sup (f := fun l ↦ Module.finrank F (V l)) (Finset.mem_univ l₀)
  have hd : RankMetric.rankMinDist F L (gabidulinCode F g k) = n - k + 1 := by
    simpa [Fintype.card_fin] using rankMinDist_gabidulinCode F hg hk1 (by simpa using hkn.le)
  have hnm : n ≤ Module.finrank F L := by
    simpa [Fintype.card_fin] using hg.fintype_card_le_finrank
  have hsum_le : ∑ l : Fin n, Module.finrank F (V l) ≤ n * s := by
    calc ∑ l : Fin n, Module.finrank F (V l)
        ≤ ∑ _ : Fin n, s := Finset.sum_le_sum fun l _ ↦ Submodule.finrank_mono (hl₀ l)
      _ = n * s := by simp
  have hlt_s : n - k < s :=
    Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hpos (hsum_le.trans (Nat.mul_le_mul_right s hnm)))
  have hexp : s - (n - k + 1) + 1 = s - (n - k) := by omega
  rw [hsup, hd, hexp]
  exact natCard_rgssCode_gabidulin_bounds_of_lt hg hk1 hkn hβ (fun l ↦ (hl₀ l).trans hspan.ge) hpos

/-- **Theorem `\ref{bounds}` (ambient-supremum subspace form)**: if all coordinate subspaces
`V l` lie in a common `F`-subspace `U ≤ L` with `Module.finrank F U = max_l Module.finrank F (V l)`
and `m * (n - k) < ∑ l, s_l`, then `U = V l₀` for a maximizing index `l₀` and both cardinality
bounds hold. -/
theorem natCard_rgssCode_gabidulin_bounds_of_ambient_sup {n : ℕ}
    {g : Fin n → L} (hg : LinearIndependent F g) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {V : Fin n → Submodule F L}
    (hamb : ∃ U : Submodule F L,
      Module.finrank F U = Finset.univ.sup (fun l ↦ Module.finrank F (V l)) ∧ ∀ l, V l ≤ U)
    (hpos : Module.finrank F L * (n - k) < ∑ l, Module.finrank F (V l)) :
    Nat.card F ^ ((∑ l, Module.finrank F (V l)) - Module.finrank F L * (n - k)) ≤
      Nat.card (rgssCode (gabidulinCode F g k) V) ∧
    Nat.card (rgssCode (gabidulinCode F g k) V) ≤
      Nat.card F ^ (Module.finrank F L *
        (Finset.univ.sup (fun l ↦ Module.finrank F (V l)) -
          RankMetric.rankMinDist F L (gabidulinCode F g k) + 1)) := by
  obtain ⟨U, hUdim, hVU⟩ := hamb
  have hn : 0 < n := by omega
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨l₀, _, hl₀_sup⟩ :=
    Finset.exists_mem_eq_sup' hne_univ (fun l ↦ Module.finrank F (V l))
  rw [Finset.sup'_eq_sup] at hl₀_sup
  have hVeq : V l₀ = U := Submodule.eq_of_le_of_finrank_eq (hVU l₀) (hl₀_sup.symm.trans hUdim.symm)
  exact natCard_rgssCode_gabidulin_bounds_of_nested hg hk1 hkn
    ⟨l₀, fun l ↦ (hVU l).trans hVeq.ge⟩ hpos

/-- **Gabidulin--Loidreau Corollary**: two-sided cardinality bounds for a subspace subcode
`subspaceSubcode (gabidulinCode F g k) V` with `n - k ≤ Module.finrank F V`. -/
theorem natCard_subspaceSubcode_gabidulin_bounds {n : ℕ}
    {g : Fin n → L} (hg : LinearIndependent F g) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (V : Submodule F L) (hds : n - k ≤ Module.finrank F V) :
    Nat.card F ^ (n * Module.finrank F V - Module.finrank F L * (n - k)) ≤
      Nat.card (subspaceSubcode (gabidulinCode F g k) V) ∧
    Nat.card (subspaceSubcode (gabidulinCode F g k) V) ≤
      Nat.card F ^ (Module.finrank F L * (Module.finrank F V - (n - k))) := by
  let s := Module.finrank F V
  let Bv : Module.Basis (Fin s) F V :=
    (Module.finBasis F V).reindex (Fintype.equivFinOfCardEq (by simp [s]))
  let β : Fin s → L := fun r ↦ (Bv r).1
  have hβ : LinearIndependent F β :=
    Bv.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hspan : Submodule.span F (Set.range β) = V := by
    have hmap :
        (Submodule.span F (Set.range Bv)).map V.subtype = Submodule.span F (Set.range β) := by
      rw [Submodule.map_span]
      congr 1
      ext x
      simp [β]
    rw [Bv.span_eq, Submodule.map_top, Submodule.range_subtype] at hmap
    exact hmap.symm
  have hbounds := natCard_rgssCode_gabidulin_bounds hg hk1 hkn hβ hds
    (V := fun _ : Fin n ↦ V) (fun _ ↦ hspan.ge)
  simpa [rgssCode_const_eq_subspaceSubcode, Finset.sum_const, smul_eq_mul, s] using hbounds

/-- **Gabidulin--Loidreau Corollary (paper hypothesis form)**: under `m * (n - k) < n * finrank F V`
alone (no extra side hypotheses), both bounds of the Gabidulin--Loidreau corollary hold. -/
theorem natCard_subspaceSubcode_gabidulin_bounds_of_lt {n : ℕ}
    {g : Fin n → L} (hg : LinearIndependent F g) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (V : Submodule F L) (hpos : Module.finrank F L * (n - k) < n * Module.finrank F V) :
    Nat.card F ^ (n * Module.finrank F V - Module.finrank F L * (n - k)) ≤
      Nat.card (subspaceSubcode (gabidulinCode F g k) V) ∧
    Nat.card (subspaceSubcode (gabidulinCode F g k) V) ≤
      Nat.card F ^ (Module.finrank F L * (Module.finrank F V - (n - k))) := by
  have hnm : n ≤ Module.finrank F L := by simpa [Fintype.card_fin] using hg.fintype_card_le_finrank
  have hds : n - k ≤ Module.finrank F V := by
    have hlt : Module.finrank F L * (n - k) < Module.finrank F L * Module.finrank F V :=
      lt_of_lt_of_le hpos (Nat.mul_le_mul_right _ hnm)
    exact (Nat.lt_of_mul_lt_mul_left hlt).le
  exact natCard_subspaceSubcode_gabidulin_bounds hg hk1 hkn V hds

/-- **Section 5 minimum rank distance inequality**: because `rgssParentMap` is injective and
rank-preserving into `parentGabidulinCode`, the minimum rank distance of the parent code is at
most that of any nonzero `rgssCode (gabidulinCode F g k) V`. -/
theorem rankMinDist_parentGabidulinCode_le_rgssCode {n : ℕ}
    {g h : Fin n → L} {k : ℕ}
    (hdm : n - k ≤ Module.finrank F L)
    (hh : LinearIndependent F h)
    (hH : (gabidulinCode F g k).IsParityCheckMatrix (gabidulinGenMat F h (n - k)))
    {s : ℕ} {β : Fin s → L} (hβ : LinearIndependent F β)
    {V : Fin n → Submodule F L} (hV : ∀ l, V l ≤ Submodule.span F (Set.range β))
    (hne : rgssCode (gabidulinCode F g k) V ≠ ⊥) :
    RankMetric.rankMinDist F L (parentGabidulinCode F β (n - k + 1)) ≤
      setRankMinDist F L (rgssCode (gabidulinCode F g k) V : Set (Fin n → L)) := by
  obtain ⟨c, hc_mem, hc0, hc_wt⟩ := exists_rankWeight_eq_setRankMinDist_submodule F L hne
  let c' : Submodule.pi Set.univ fun _ : Fin n ↦ Submodule.span F (Set.range β) :=
    ⟨c, Submodule.mem_pi.mpr fun l _ ↦ hV l ((mem_rgssCode_iff.mp hc_mem).2 l)⟩
  let w := rgssParentMap hβ h c'
  have hw_mem : w ∈ parentGabidulinCode F β (n - k + 1) :=
    rgssParentMap_mem_parentGabidulinCode hdm hH hβ hV hc_mem
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hc'0 : c' = 0 :=
      rgssParentMap_injective hβ hh (hw0.trans (map_zero (rgssParentMap hβ h)).symm)
    exact hc0 (congrArg Subtype.val hc'0)
  calc RankMetric.rankMinDist F L (parentGabidulinCode F β (n - k + 1))
      ≤ RankMetric.rankWeight F L w := RankMetric.rankMinDist_le_rankWeight F L hw_mem hw_ne
    _ = RankMetric.rankWeight F L c := rankWeight_rgssParentMap hβ hh c'
    _ = setRankMinDist F L (rgssCode (gabidulinCode F g k) V : Set (Fin n → L)) := hc_wt

/-- Joint non-vacuity witness for Theorem `\ref{bounds}` over $F = \mathbb{F}_2$ and
$L = \mathbb{F}_{16}$ ($m = 4, n = 3, k = 2, d = 2$) with strictly unequal nested subspaces
$V_0 \le V_2$, $V_1 \le V_2$ ($\dim V_0 = 2$, $\dim V_1 = 3$, $\dim V_2 = 3$), nonzero RGSS code,
and positive lower-bound exponent $\sum_l \dim V_l - m(n - k) = 8 - 4 = 4 > 0$. -/
theorem exists_rgss_gabidulin_bounds_witness :
    ∃ (g : Fin 3 → GaloisField 2 4)
      (V : Fin 3 → Submodule (ZMod 2) (GaloisField 2 4)),
      LinearIndependent (ZMod 2) g ∧
      V 0 ≤ V 2 ∧
      V 1 ≤ V 2 ∧
      Module.finrank (ZMod 2) (V 0) = 2 ∧
      Module.finrank (ZMod 2) (V 1) = 3 ∧
      Module.finrank (ZMod 2) (V 2) = 3 ∧
      rgssCode (gabidulinCode (ZMod 2) g 2) V ≠ ⊥ ∧
      Module.finrank (ZMod 2) (GaloisField 2 4) * (3 - 2) <
        ∑ l : Fin 3, Module.finrank (ZMod 2) (V l) := by
  let F := ZMod 2
  let L := GaloisField 2 4
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm : Module.finrank F L = 4 := GaloisField.finrank 2 (by norm_num : (4 : ℕ) ≠ 0)
  let B : Module.Basis (Fin 4) F L :=
    (Module.finBasis F L).reindex (Fintype.equivFinOfCardEq (by simp [hm]))
  let g : Fin 3 → L := fun i ↦ B ⟨i.val, by omega⟩
  have hg : LinearIndependent F g :=
    B.linearIndependent.comp (fun i : Fin 3 ↦ ⟨i.val, by omega⟩) (fun a b hab ↦
      Fin.ext (Fin.mk.inj hab))
  let b₀ : Fin 2 → L := ![B 0, B 1]
  have hb₀ : LinearIndependent F b₀ := by
    have hsub : LinearIndependent F (B ∘ Fin.castLE (by omega : 2 ≤ 4)) :=
      B.linearIndependent.comp _ (Fin.castLE_injective (by omega : 2 ≤ 4))
    convert hsub using 1
    ext i; fin_cases i <;> rfl
  let V₀ : Submodule F L := Submodule.span F (Set.range b₀)
  have hdimV₀ : Module.finrank F V₀ = 2 := by
    simpa [V₀, Fintype.card_fin] using finrank_span_eq_card hb₀
  let b₁ : Fin 3 → L := ![B 0, B 1, B 2]
  have hb₁ : LinearIndependent F b₁ := by
    have hsub : LinearIndependent F (B ∘ Fin.castLE (by omega : 3 ≤ 4)) :=
      B.linearIndependent.comp _ (Fin.castLE_injective (by omega : 3 ≤ 4))
    convert hsub using 1
    ext i; fin_cases i <;> rfl
  let V₁ : Submodule F L := Submodule.span F (Set.range b₁)
  have hdimV₁ : Module.finrank F V₁ = 3 := by
    simpa [V₁, Fintype.card_fin] using finrank_span_eq_card hb₁
  have hV₀₁ : V₀ ≤ V₁ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
  let V : Fin 3 → Submodule F L := ![V₀, V₁, V₁]
  have hdimV : ∀ l : Fin 3, Module.finrank F (V l) = if l.val = 0 then 2 else 3 := by
    intro l
    fin_cases l
    · exact hdimV₀
    · exact hdimV₁
    · exact hdimV₁
  have hsumV : ∑ l : Fin 3, Module.finrank F (V l) = 8 := by
    rw [Fin.sum_univ_three, hdimV 0, hdimV 1, hdimV 2]
    decide
  have hpos : Module.finrank F L * (3 - 2) < ∑ l : Fin 3, Module.finrank F (V l) := by
    rw [hm, hsumV]
    omega
  have hmax : ∃ l₀ : Fin 3, ∀ l, V l ≤ V l₀ := ⟨2, fun l ↦ by fin_cases l <;> simp [V, hV₀₁]⟩
  have hne : rgssCode (gabidulinCode F g 2) V ≠ ⊥ := by
    have hlow := (natCard_rgssCode_gabidulin_bounds_of_nested hg
      (by omega : 1 ≤ 2) (by omega : 2 < 3) hmax hpos).1
    intro hbot
    have hcard_bot : Nat.card (rgssCode (gabidulinCode F g 2) V) = 1 := by
      rw [hbot]
      exact Nat.card_unique
    have hcard_low :
        Nat.card F ^ ((∑ l : Fin 3, Module.finrank F (V l)) - Module.finrank F L * (3 - 2)) =
          16 := by
      rw [hm, hsumV]
      simp [F]
    rw [hcard_low, hcard_bot] at hlow
    omega
  exact ⟨g, V, hg, hV₀₁, le_rfl, hdimV₀, hdimV₁, hdimV₁, hne, hpos⟩

end ParentEmbeddingAndBounds

end Papers.arxiv_2301_12523
