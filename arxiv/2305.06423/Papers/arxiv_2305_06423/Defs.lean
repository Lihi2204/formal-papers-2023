module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emma Andrade, Jessalyn Bolkema, Thomas
   Dexter, Harrison Eggers, Victoria Luongo, Felice Manganiello, Luke Szramowski, "CSS-T Codes
   from Reed Muller Codes", arXiv:2305.06423 (v2), https://arxiv.org/abs/2305.06423, DOI:
   https://doi.org/10.1109/JSAIT.2025.3583217. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.EpsilonBalanced
public import PaperLib.InformationTheory.Coding.ReedMuller.AffineAction
public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight
public import PaperLib.InformationTheory.QuantumCode.CSS
public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.Duality
public import TauCeti.InformationTheory.Coding.Puncture.Basic

/-!
# Definitions and Notation for CSS-T Codes from Reed–Muller Codes

Core definitions and basic structural properties from Section 2 and
Section 4 of Andrade et al., *CSS-T Codes from Reed-Muller Codes*
(`arXiv:2305.06423v2`).

## Main declarations

* `Papers.arxiv_2305_06423.CSSPair` and `Papers.arxiv_2305_06423.cssCodeOfPair`:
  Calderbank–Shor–Steane (CSS) code associated to a nested pair $C_2 \subseteq C_1$ of binary
  linear codes, together with its logical qubit count and minimum distance bound.
* `Papers.arxiv_2305_06423.IsNonDegenerateCSS` and
  `Papers.arxiv_2305_06423.isNonDegenerateCSS_cssCodeOfPair_iff`: non-degeneracy for CSS
  codes and its equivalence to $d(\mathrm{CSS}(C_1, C_2)) = \min(d(C_1), d(C_2^\perp))$.
* `Papers.arxiv_2305_06423.supportSet`, `Papers.arxiv_2305_06423.punctureDel`, and
  `Papers.arxiv_2305_06423.shortenDel`: coordinate support and puncturing/shortening by
  deleting an index set $I$.
* `Papers.arxiv_2305_06423.IsCSSTPair` and `Papers.arxiv_2305_06423.IsCSSTCode`:
  the CSS-T condition.
* `Papers.arxiv_2305_06423.rmCode`: binary Reed–Muller code $\mathrm{RM}(r, m)$ and its
  evaluation characterization, dimension formula, minimum distance, nesting, and duality.
* `Papers.arxiv_2305_06423.codeRate`, `Papers.arxiv_2305_06423.relMinDist`,
  `Papers.arxiv_2305_06423.cssRate`, and `Papers.arxiv_2305_06423.cssRelMinDist`:
  code rate and relative minimum distance for classical and CSS codes.

## Source correspondence

* Section 2 (`main-3.tex`, lines 76–112): CSS codes, CSS-T codes
  (Definition 1), binary Reed–Muller codes (Definition 2), and codeword support.
* Section 4 (`main-3.tex`, lines 258–265): puncturing and shortening by an index set
  (Definition 10) and their duality relation (Theorem 11).

## Formalization notes

See `Papers/arxiv_2305_06423/README.md` (`## Formalization Notes`) regarding the logical qubit
dimension expression in Theorem 14.
-/

@[expose] public section

namespace Papers.arxiv_2305_06423

open Matrix Submodule TauCeti

section SupportAndOperations

variable {F ι : Type*}

/-- The support of a word `x : ι → F` as the set of coordinates where `x i ≠ 0`, reusing
`Function.support`. -/
abbrev supportSet [Zero F] (x : ι → F) : Set ι :=
  Function.support x

/-- Definitional formula for `supportSet`. -/
theorem supportSet_def [Zero F] (x : ι → F) :
    supportSet x = {i : ι | x i ≠ 0} :=
  rfl

/-- Membership characterization for `supportSet`. -/
theorem mem_supportSet_iff [Zero F] {x : ι → F} {i : ι} :
    i ∈ supportSet x ↔ x i ≠ 0 :=
  Iff.rfl

/-- Decidable membership predicate for `supportSet x`. -/
scoped instance instDecidablePredSupportSet [Zero F] [DecidableEq F] (x : ι → F) :
    DecidablePred (· ∈ supportSet x) :=
  fun i ↦ inferInstanceAs (Decidable (x i ≠ 0))

/-- On a finite coordinate type, the cardinality of `supportSet x` equals `hammingNorm x`. -/
theorem card_supportSet [Zero F] [DecidableEq F] [Fintype ι] (x : ι → F)
    [Fintype (supportSet x)] :
    Fintype.card (supportSet x) = hammingNorm x := by
  classical
  rw [Fintype.card_of_subtype (Finset.univ.filter fun i ↦ x i ≠ 0) (fun i ↦ by simp)]
  rfl

/-- Puncturing a linear code `C` on an index set `I` deletes the coordinates in `I` and retains
those in `Iᶜ` (Definition 10 of `arXiv:2305.06423v2`). -/
noncomputable def punctureDel [Field F] (C : LinearCode F ι) (I : Set ι) :
    LinearCode F (Iᶜ : Set ι) :=
  TauCeti.puncture C Iᶜ

/-- Definitional formula for `punctureDel`. -/
theorem punctureDel_def [Field F] (C : LinearCode F ι) (I : Set ι) :
    punctureDel C I = TauCeti.puncture C Iᶜ :=
  rfl

/-- Shortening a linear code `C` on an index set `I` restricts to codewords vanishing on `I` and
deletes the coordinates in `I` (Definition 10 of `arXiv:2305.06423v2`). -/
noncomputable def shortenDel [Field F] (C : LinearCode F ι) (I : Set ι) :
    LinearCode F (Iᶜ : Set ι) :=
  TauCeti.shorten C Iᶜ

/-- Definitional formula for `shortenDel`. -/
theorem shortenDel_def [Field F] (C : LinearCode F ι) (I : Set ι) :
    shortenDel C I = TauCeti.shorten C Iᶜ :=
  rfl

/-- Theorem 11: for a linear code `C` and deleted index set `I`,
`shorten(C, I)⊥ = puncture(C⊥, I)`. -/
theorem euclideanDual_shortenDel [Field F] [Fintype ι] (C : LinearCode F ι) (I : Set ι)
    [Fintype (Iᶜ : Set ι)] :
    (shortenDel C I).euclideanDual = punctureDel C.euclideanDual I :=
  TauCeti.euclideanDual_shorten Iᶜ C

/-- Dual counterpart of Theorem 11:
`puncture(C, I)⊥ = shorten(C⊥, I)`. -/
theorem euclideanDual_punctureDel [Field F] [Fintype ι] (C : LinearCode F ι) (I : Set ι)
    [Fintype (Iᶜ : Set ι)] :
    (punctureDel C I).euclideanDual = shortenDel C.euclideanDual I :=
  TauCeti.euclideanDual_puncture Iᶜ C

end SupportAndOperations

section CSSAndCSST

/-- A pair `(C₁, C₂)` of binary linear codes forms a CSS pair when `C₂ ≤ C₁`. -/
def CSSPair {ι : Type*} (C₁ C₂ : LinearCode (ZMod 2) ι) : Prop :=
  C₂ ≤ C₁

/-- Definitional formula for `CSSPair`. -/
theorem cssPair_def {ι : Type*} (C₁ C₂ : LinearCode (ZMod 2) ι) :
    CSSPair C₁ C₂ ↔ C₂ ≤ C₁ :=
  Iff.rfl

variable {ι : Type*} [Fintype ι]

/-- Generator matrix of a finite-dimensional linear code formed from its canonical finite basis. -/
noncomputable def basisMatrix {F : Type*} [Field F] (C : LinearCode F ι) :
    Matrix (Fin (Module.finrank F C)) ι F :=
  Matrix.of fun r ↦ (Module.finBasis F C r : ι → F)

/-- The row space of `basisMatrix C` equals `C`. -/
theorem generatedBy_basisMatrix {F : Type*} [Field F] (C : LinearCode F ι) :
    (basisMatrix C).generatedBy = C := by
  have hb := LinearCode.isGeneratorMatrix_of_basis (Module.finBasis F C)
  exact (LinearCode.isGeneratorMatrix_def C (basisMatrix C)).mp hb

/-- Canonical `TauCeti.CSSCode` associated to a nested pair `C₂ ≤ C₁` of binary linear codes,
with X-stabilizer code `C₂` and Z-stabilizer code `C₁⊥`. -/
noncomputable def cssCodeOfPair {C₁ C₂ : LinearCode (ZMod 2) ι} (h : CSSPair C₁ C₂) :
    TauCeti.CSSCode (ZMod 2) ι
      (Fin (Module.finrank (ZMod 2) C₂))
      (Fin (Module.finrank (ZMod 2) C₁.euclideanDual)) where
  checkX := basisMatrix C₂
  checkZ := basisMatrix C₁.euclideanDual
  comm := by
    change IsCSSPair (basisMatrix C₂) (basisMatrix C₁.euclideanDual)
    rw [isCSSPair_iff_generatedBy_le_checkedBy, generatedBy_basisMatrix,
      Matrix.checkedBy_eq_euclideanDual_generatedBy, generatedBy_basisMatrix,
      Submodule.euclideanDual_euclideanDual]
    exact h

@[simp]
theorem cssCodeOfPair_stabX {C₁ C₂ : LinearCode (ZMod 2) ι} (h : CSSPair C₁ C₂) :
    (cssCodeOfPair h).stabX = C₂ :=
  generatedBy_basisMatrix C₂

@[simp]
theorem cssCodeOfPair_stabZ {C₁ C₂ : LinearCode (ZMod 2) ι} (h : CSSPair C₁ C₂) :
    (cssCodeOfPair h).stabZ = C₁.euclideanDual :=
  generatedBy_basisMatrix C₁.euclideanDual

@[simp]
theorem cssCodeOfPair_codeX {C₁ C₂ : LinearCode (ZMod 2) ι} (h : CSSPair C₁ C₂) :
    (cssCodeOfPair h).codeX = C₁ := by
  calc
    (cssCodeOfPair h).codeX = (basisMatrix C₁.euclideanDual).checkedBy := rfl
    _ = (basisMatrix C₁.euclideanDual).generatedBy.euclideanDual :=
      Matrix.checkedBy_eq_euclideanDual_generatedBy _
    _ = C₁.euclideanDual.euclideanDual := by rw [generatedBy_basisMatrix]
    _ = C₁ := Submodule.euclideanDual_euclideanDual C₁

@[simp]
theorem cssCodeOfPair_codeZ {C₁ C₂ : LinearCode (ZMod 2) ι} (h : CSSPair C₁ C₂) :
    (cssCodeOfPair h).codeZ = C₂.euclideanDual := by
  calc
    (cssCodeOfPair h).codeZ = (basisMatrix C₂).checkedBy := rfl
    _ = (basisMatrix C₂).generatedBy.euclideanDual :=
      Matrix.checkedBy_eq_euclideanDual_generatedBy _
    _ = C₂.euclideanDual := by rw [generatedBy_basisMatrix]

/-- The logical qubit count of `cssCodeOfPair h` equals `dim C₁ - dim C₂`. -/
@[simp]
theorem cssCodeOfPair_logicalQubits {C₁ C₂ : LinearCode (ZMod 2) ι} (h : CSSPair C₁ C₂) :
    (cssCodeOfPair h).logicalQubits =
      Module.finrank (ZMod 2) C₁ - Module.finrank (ZMod 2) C₂ := by
  rw [CSSCode.logicalQubits_def, cssCodeOfPair, ← Matrix.finrank_generatedBy,
    ← Matrix.finrank_generatedBy, generatedBy_basisMatrix, generatedBy_basisMatrix]
  have hdual := Submodule.finrank_add_finrank_euclideanDual C₁
  omega

/-- The quantum minimum distance of `cssCodeOfPair h` is at least
`min (hammingMinDist C₁) (hammingMinDist C₂⊥)` when `0 < logicalQubits`. -/
theorem le_cssCodeOfPair_minDist {C₁ C₂ : LinearCode (ZMod 2) ι} (h : CSSPair C₁ C₂)
    (hk : 0 < (cssCodeOfPair h).logicalQubits) :
    min (Set.hammingMinDist (C₁ : Set (ι → ZMod 2)))
      (Set.hammingMinDist (C₂.euclideanDual : Set (ι → ZMod 2))) ≤
      (cssCodeOfPair h).minDist := by
  apply CSSCode.le_minDist
  · apply CSSCode.le_distX _ hk
    intro x hx hxS
    rw [cssCodeOfPair_codeX] at hx
    rw [cssCodeOfPair_stabX] at hxS
    have hx0 : x ≠ 0 := fun h0 ↦ hxS (h0 ▸ C₂.zero_mem)
    exact (min_le_left _ _).trans (Set.hammingMinDist_le_hammingNorm C₁.zero_mem hx hx0)
  · apply CSSCode.le_distZ _ hk
    intro z hz hzS
    rw [cssCodeOfPair_codeZ] at hz
    rw [cssCodeOfPair_stabZ] at hzS
    have hz0 : z ≠ 0 := fun h0 ↦ hzS (h0 ▸ C₁.euclideanDual.zero_mem)
    exact (min_le_right _ _).trans
      (Set.hammingMinDist_le_hammingNorm C₂.euclideanDual.zero_mem hz hz0)

/-- A CSS code `Q` is non-degenerate when every nonzero X-stabilizer in `Q.stabX` and every
nonzero Z-stabilizer in `Q.stabZ` has Hamming weight at least `Q.minDist`. -/
def IsNonDegenerateCSS {F : Type*} [Field F] [DecidableEq F] {ρX ρZ : Type*}
    [Fintype ρX] [Fintype ρZ] (Q : TauCeti.CSSCode F ι ρX ρZ) : Prop :=
  (∀ x ∈ Q.stabX, x ≠ 0 → Q.minDist ≤ hammingNorm x) ∧
    (∀ z ∈ Q.stabZ, z ≠ 0 → Q.minDist ≤ hammingNorm z)

/-- Definitional unfolding of `IsNonDegenerateCSS`. -/
theorem isNonDegenerateCSS_def {F : Type*} [Field F] [DecidableEq F] {ρX ρZ : Type*}
    [Fintype ρX] [Fintype ρZ] (Q : TauCeti.CSSCode F ι ρX ρZ) :
    IsNonDegenerateCSS Q ↔
      (∀ x ∈ Q.stabX, x ≠ 0 → Q.minDist ≤ hammingNorm x) ∧
        (∀ z ∈ Q.stabZ, z ≠ 0 → Q.minDist ≤ hammingNorm z) :=
  Iff.rfl

/-- For a CSS pair `(C₁, C₂)` with `0 < logicalQubits`, non-degeneracy implies exact equality
`(cssCodeOfPair h).minDist = min (hammingMinDist C₁) (hammingMinDist C₂⊥)`. -/
theorem cssCodeOfPair_minDist_eq_of_isNonDegenerate {C₁ C₂ : LinearCode (ZMod 2) ι}
    (h : CSSPair C₁ C₂) (hk : 0 < (cssCodeOfPair h).logicalQubits)
    (hnd : IsNonDegenerateCSS (cssCodeOfPair h)) :
    (cssCodeOfPair h).minDist =
      min (Set.hammingMinDist (C₁ : Set (ι → ZMod 2)))
        (Set.hammingMinDist (C₂.euclideanDual : Set (ι → ZMod 2))) := by
  refine le_antisymm (le_min ?_ ?_) (le_cssCodeOfPair_minDist h hk)
  · have hk' := hk
    rw [cssCodeOfPair_logicalQubits] at hk'
    have hne : C₁.toAddSubgroup ≠ ⊥ := by
      intro hbot
      have h0 : C₁ = ⊥ := SetLike.ext fun v ↦ by
        simpa using SetLike.ext_iff.mp hbot v
      rw [h0, finrank_bot] at hk'
      omega
    obtain ⟨x, hx₁, hx0, hxn⟩ := Set.exists_hammingNorm_eq_hammingMinDist hne
    change hammingNorm x = (C₁ : Set (ι → ZMod 2)).hammingMinDist at hxn
    rw [← hxn]
    by_cases hx₂ : x ∈ (cssCodeOfPair h).stabX
    · exact hnd.1 x hx₂ hx0
    · exact CSSCode.minDist_le_of_distX _
        (CSSCode.distX_le _ (by rwa [cssCodeOfPair_codeX]) hx₂)
  · have hk' := hk
    rw [cssCodeOfPair_logicalQubits] at hk'
    have hdual₁ := Submodule.finrank_add_finrank_euclideanDual C₁
    have hdual₂ := Submodule.finrank_add_finrank_euclideanDual C₂
    have hne : C₂.euclideanDual.toAddSubgroup ≠ ⊥ := by
      intro hbot
      have h0 : C₂.euclideanDual = ⊥ := SetLike.ext fun v ↦ by
        simpa using SetLike.ext_iff.mp hbot v
      rw [h0, finrank_bot] at hdual₂
      omega
    obtain ⟨z, hz₂, hz0, hzn⟩ := Set.exists_hammingNorm_eq_hammingMinDist hne
    change hammingNorm z = (C₂.euclideanDual : Set (ι → ZMod 2)).hammingMinDist at hzn
    rw [← hzn]
    by_cases hz₁ : z ∈ (cssCodeOfPair h).stabZ
    · exact hnd.2 z hz₁ hz0
    · exact CSSCode.minDist_le_of_distZ _
        (CSSCode.distZ_le _ (by rwa [cssCodeOfPair_codeZ]) hz₁)

/-- For a CSS pair `(C₁, C₂)` with `0 < logicalQubits`, `cssCodeOfPair h` is non-degenerate if
and only if `(cssCodeOfPair h).minDist = min (hammingMinDist C₁) (hammingMinDist C₂⊥)`. -/
theorem isNonDegenerateCSS_cssCodeOfPair_iff {C₁ C₂ : LinearCode (ZMod 2) ι}
    (h : CSSPair C₁ C₂) (hk : 0 < (cssCodeOfPair h).logicalQubits) :
    IsNonDegenerateCSS (cssCodeOfPair h) ↔
      (cssCodeOfPair h).minDist =
        min (Set.hammingMinDist (C₁ : Set (ι → ZMod 2)))
          (Set.hammingMinDist (C₂.euclideanDual : Set (ι → ZMod 2))) := by
  refine ⟨cssCodeOfPair_minDist_eq_of_isNonDegenerate h hk, fun hmin ↦ ⟨?_, ?_⟩⟩
  · intro x hx hx0
    rw [cssCodeOfPair_stabX] at hx
    rw [hmin]
    exact (min_le_left _ _).trans (Set.hammingMinDist_le_hammingNorm C₁.zero_mem (h hx) hx0)
  · intro z hz hz0
    rw [cssCodeOfPair_stabZ] at hz
    rw [hmin]
    exact (min_le_right _ _).trans
      (Set.hammingMinDist_le_hammingNorm C₂.euclideanDual.zero_mem
        (Submodule.euclideanDual_antitone h hz) hz0)

/-- Definition 1: a pair `(C₁, C₂)` of binary linear codes defines a CSS-T
code when `C₂ ≤ C₁`, `C₂` is an even code, and for every `x ∈ C₂`, the restriction of `C₁⊥`
supported on `x` (`TauCeti.shorten C₁.euclideanDual (supportSet x)`) contains a self-dual
code. -/
def IsCSSTPair (C₁ C₂ : LinearCode (ZMod 2) ι) : Prop :=
  CSSPair C₁ C₂ ∧
    TauCeti.BinaryCode.IsEven C₂ ∧
    ∀ x ∈ C₂, ∃ D : LinearCode (ZMod 2) (supportSet x),
      D ≤ TauCeti.shorten C₁.euclideanDual (supportSet x) ∧ D.IsSelfDual

/-- Definitional unfolding of `IsCSSTPair`. -/
theorem isCSSTPair_def (C₁ C₂ : LinearCode (ZMod 2) ι) :
    IsCSSTPair C₁ C₂ ↔
      CSSPair C₁ C₂ ∧
        TauCeti.BinaryCode.IsEven C₂ ∧
        ∀ x ∈ C₂, ∃ D : LinearCode (ZMod 2) (supportSet x),
          D ≤ TauCeti.shorten C₁.euclideanDual (supportSet x) ∧ D.IsSelfDual :=
  Iff.rfl

/-- A `TauCeti.CSSCode` over `ZMod 2` is a CSS-T code when `(Q.codeX, Q.stabX)` satisfies
`IsCSSTPair`. -/
def IsCSSTCode {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]
    (Q : TauCeti.CSSCode (ZMod 2) ι ρX ρZ) : Prop :=
  IsCSSTPair Q.codeX Q.stabX

/-- Definitional unfolding of `IsCSSTCode`. -/
theorem isCSSTCode_def {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]
    (Q : TauCeti.CSSCode (ZMod 2) ι ρX ρZ) :
    IsCSSTCode Q ↔ IsCSSTPair Q.codeX Q.stabX :=
  Iff.rfl

/-- `cssCodeOfPair h` is a CSS-T code if and only if `IsCSSTPair C₁ C₂`. -/
@[simp]
theorem isCSSTCode_cssCodeOfPair_iff {C₁ C₂ : LinearCode (ZMod 2) ι} (h : CSSPair C₁ C₂) :
    IsCSSTCode (cssCodeOfPair h) ↔ IsCSSTPair C₁ C₂ := by
  simp [IsCSSTCode]

end CSSAndCSST

section ReedMuller

/-- Definition 2: the $r$-th order binary Reed–Muller code $\mathrm{RM}(r, m)$ of length $2^m$. -/
def rmCode (r m : ℕ) : LinearCode (ZMod 2) (Fin m → ZMod 2) :=
  TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m

/-- Definitional formula for `rmCode`. -/
theorem rmCode_def (r m : ℕ) :
    rmCode r m = TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m :=
  rfl

/-- Evaluation characterization of `rmCode r m` matching Definition 2 of `arXiv:2305.06423v2`:
`rmCode r m` consists precisely of evaluations of $m$-variable polynomials over $\mathbb{F}_2$
of total degree at most $r$. -/
theorem mem_rmCode_iff_exists_totalDegree_le {r m : ℕ} {c : (Fin m → ZMod 2) → ZMod 2} :
    c ∈ rmCode r m ↔
      ∃ f : MvPolynomial (Fin m) (ZMod 2),
        f.totalDegree ≤ r ∧ evalFuncLinearMap (ZMod 2) m f = c := by
  constructor
  · intro hc
    rw [rmCode_def, reedMullerCode_def] at hc
    induction hc using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, hi, rfl⟩
      simp only [Finset.mem_coe, mem_reducedExponentsLE_iff] at hi
      refine ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm i) 1, ?_,
        evalFuncLinearMap_monomial_one (ZMod 2) _⟩
      rw [MvPolynomial.totalDegree_monomial _ (one_ne_zero : (1 : ZMod 2) ≠ 0)]
      have hsum : ((Finsupp.equivFunOnFinite.symm i).sum fun _ e ↦ e) = ∑ j : Fin m, i j :=
        Finsupp.sum_fintype _ (fun _ e ↦ e) (fun _ ↦ rfl)
      rw [← Nat.cast_sum] at hi
      omega
    | zero => exact ⟨0, by simp, map_zero _⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨fx, hfx, rfl⟩
      rcases ihy with ⟨fy, hfy, rfl⟩
      exact ⟨fx + fy, (MvPolynomial.totalDegree_add fx fy).trans (max_le hfx hfy), map_add _ _ _⟩
    | smul a x _ ihx =>
      rcases ihx with ⟨fx, hfx, rfl⟩
      exact ⟨a • fx, (MvPolynomial.totalDegree_smul_le a fx).trans hfx, map_smul _ _ _⟩
  · rintro ⟨f, hf, rfl⟩
    exact eval_mem_reedMullerCode_of_totalDegree_le (ZMod 2) hf

/-- Binary Reed–Muller codes are nested: `r₂ ≤ r₁ → rmCode r₂ m ≤ rmCode r₁ m`. -/
theorem rmCode_mono {r₁ r₂ : ℕ} (h : r₂ ≤ r₁) (m : ℕ) :
    rmCode r₂ m ≤ rmCode r₁ m :=
  TauCeti.reedMullerCode_mono (ZMod 2) (Int.ofNat_le.mpr h) m

/-- Euclidean dual of a binary Reed–Muller code: `rmCode r m⊥ = rmCode (m - 1 - r) m` for
`r < m`. -/
theorem euclideanDual_rmCode {r m : ℕ} (hrm : r < m) :
    (rmCode r m).euclideanDual = rmCode (m - 1 - r) m := by
  rw [rmCode_def, rmCode_def, TauCeti.euclideanDual_reedMullerCode]
  congr 1
  simp only [ZMod.card]
  omega

/-- Dimension of `rmCode r m`:
`finrank (rmCode r m) = ∑ i ∈ range (r + 1), m.choose i`. -/
theorem finrank_rmCode (r m : ℕ) :
    Module.finrank (ZMod 2) (rmCode r m) = ∑ i ∈ Finset.range (r + 1), m.choose i := by
  rw [rmCode_def, finrank_reedMullerCode, ZMod.card]
  let suppSetOf : (Fin m → ℕ) → Finset (Fin m) := fun i ↦ Finset.univ.filter fun j ↦ i j = 1
  have hmem_iff : ∀ i : Fin m → ℕ,
      i ∈ (reducedExponents 2 m).filter (fun i ↦ (∑ j, i j : ℤ) ≤ (r : ℤ)) ↔
        (∀ j, i j < 2) ∧ (suppSetOf i).card ≤ r := by
    intro i
    simp only [Finset.mem_filter, mem_reducedExponents_iff, suppSetOf]
    refine ⟨fun ⟨h2, hsum⟩ ↦ ⟨h2, ?_⟩, fun ⟨h2, hcard⟩ ↦ ⟨h2, ?_⟩⟩
    · have heq : (Finset.univ.filter fun j : Fin m ↦ i j = 1).card = ∑ j : Fin m, i j := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := h2 j
        interval_cases (i j) <;> simp
      rw [← Nat.cast_sum] at hsum
      omega
    · have heq : (Finset.univ.filter fun j : Fin m ↦ i j = 1).card = ∑ j : Fin m, i j := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := h2 j
        interval_cases (i j) <;> simp
      rw [← Nat.cast_sum]
      omega
  have hbij :
      ((reducedExponents 2 m).filter fun i ↦ (∑ j, i j : ℤ) ≤ (r : ℤ)).card =
        ((Finset.range (r + 1)).biUnion
          fun k ↦ (Finset.univ : Finset (Fin m)).powersetCard k).card := by
    refine Finset.card_bij (fun i _ ↦ suppSetOf i) (fun i hi ↦ ?_) (fun a ha b hb hab ↦ ?_)
      (fun S hS ↦ ?_)
    · rw [Finset.mem_biUnion]
      obtain ⟨_, hcard⟩ := (hmem_iff i).mp hi
      exact ⟨(suppSetOf i).card, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
    · obtain ⟨ha2, _⟩ := (hmem_iff a).mp ha
      obtain ⟨hb2, _⟩ := (hmem_iff b).mp hb
      ext j
      have hj : j ∈ suppSetOf a ↔ j ∈ suppSetOf b := by rw [hab]
      simp only [suppSetOf, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have ha_j := ha2 j
      have hb_j := hb2 j
      interval_cases (a j) <;> interval_cases (b j) <;> simp_all
    · rw [Finset.mem_biUnion] at hS
      rcases hS with ⟨k, hk, hSk⟩
      rw [Finset.mem_powersetCard] at hSk
      refine ⟨fun j ↦ if j ∈ S then 1 else 0,
        (hmem_iff _).mpr ⟨fun j ↦ by split_ifs <;> omega, ?_⟩, ?_⟩
      · have heq : suppSetOf (fun j ↦ if j ∈ S then 1 else 0) = S := by
          ext j; simp [suppSetOf]
        rw [heq, hSk.2]
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      · ext j
        simp only [suppSetOf, Finset.mem_filter, Finset.mem_univ, true_and, ite_eq_left_iff,
          zero_ne_one, imp_false, Decidable.not_not]
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro k₁ _ k₂ _ hne S hS₁ hS₂ A hA
    have h1 := Finset.mem_powersetCard.mp (hS₁ hA)
    have h2 := Finset.mem_powersetCard.mp (hS₂ hA)
    exact absurd (h1.2.symm.trans h2.2) hne

/-- Minimum Hamming distance of `rmCode r m` for `r ≤ m`:
`hammingMinDist (rmCode r m) = 2 ^ (m - r)`. -/
theorem hammingMinDist_rmCode {r m : ℕ} (hrm : r ≤ m) :
    Set.hammingMinDist (rmCode r m : Set ((Fin m → ZMod 2) → ZMod 2)) = 2 ^ (m - r) :=
  TauCeti.hammingMinDist_reedMullerCode_zmod_two hrm

/-- The all-ones word belongs to `rmCode r m` for all `r, m : ℕ`. -/
theorem one_mem_rmCode (r m : ℕ) :
    (1 : (Fin m → ZMod 2) → ZMod 2) ∈ rmCode r m := by
  rw [mem_rmCode_iff_exists_totalDegree_le]
  exact ⟨1, by simp, by ext x; simp⟩

/-- For `m ≤ r`, the Reed–Muller code `rmCode r m` is the full ambient space `⊤`. -/
theorem rmCode_eq_top_of_le {r m : ℕ} (hmr : m ≤ r) :
    rmCode r m = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_rmCode, Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin,
    ZMod.card]
  have hsub : Finset.range (m + 1) ⊆ Finset.range (r + 1) :=
    Finset.range_mono (Nat.succ_le_succ hmr)
  have hzero : ∀ i ∈ Finset.range (r + 1), i ∉ Finset.range (m + 1) → m.choose i = 0 := by
    intro i _ hi
    simp only [Finset.mem_range, not_lt] at hi
    exact Nat.choose_eq_zero_of_lt hi
  rw [← Finset.sum_subset hsub hzero, Nat.sum_range_choose]

/-- For all `r, m : ℕ`, `rmCode (min r m) m = rmCode r m`. -/
theorem rmCode_min (r m : ℕ) :
    rmCode (min r m) m = rmCode r m := by
  rcases le_total r m with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, rmCode_eq_top_of_le le_rfl, rmCode_eq_top_of_le h]

end ReedMuller

section RatesAndDistances

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Rate of a linear code `C : LinearCode F ι`: `dim C / length`, reusing canonical
`Coding.codeRate`. -/
noncomputable abbrev codeRate [Fintype F] (C : LinearCode F ι) : ℝ :=
  Coding.codeRate (C : Set (ι → F))

/-- Definitional formula for `codeRate`. -/
theorem codeRate_def [Fintype F] (C : LinearCode F ι) :
    codeRate C = (Module.finrank F C : ℝ) / (Fintype.card ι : ℝ) := by
  rw [codeRate, Coding.codeRate_def]
  have hcard : Nat.card (C : Set (ι → F)) = Fintype.card F ^ Module.finrank F C := by
    let _ : Fintype C := Fintype.ofFinite C
    change Nat.card C = Fintype.card F ^ Module.finrank F C
    rw [Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank (K := F) (V := C)
  have hlog : Real.logb (Fintype.card F : ℝ) (Nat.card (C : Set (ι → F)) : ℝ) =
      (Module.finrank F C : ℝ) := by
    rw [hcard, Nat.cast_pow, Real.logb, Real.log_pow]
    have hgt : (1 : ℝ) < (Fintype.card F : ℝ) := by
      exact_mod_cast Fintype.one_lt_card (α := F)
    have hne : Real.log (Fintype.card F : ℝ) ≠ 0 := (Real.log_pos hgt).ne'
    field_simp [hne]
  rw [hlog]

/-- `codeRate C` is nonnegative for any linear code `C` over a finite field. -/
theorem codeRate_nonneg [Fintype F] (C : LinearCode F ι) :
    0 ≤ codeRate C := by
  rw [codeRate_def]
  positivity

/-- Relative minimum distance of a linear code `C : LinearCode F ι`: `d(C) / length`, reusing
canonical `Coding.codeRelDist`. -/
noncomputable abbrev relMinDist [DecidableEq F] (C : LinearCode F ι) : ℝ :=
  Coding.codeRelDist (C : Set (ι → F))

/-- Definitional formula for `relMinDist`. -/
theorem relMinDist_def [DecidableEq F] (C : LinearCode F ι) :
    relMinDist C = (Set.hammingMinDist (C : Set (ι → F)) : ℝ) / (Fintype.card ι : ℝ) :=
  Coding.codeRelDist_def (C : Set (ι → F))

/-- Rate of a CSS quantum code: `logicalQubits / length`. -/
noncomputable def cssRate {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]
    (Q : TauCeti.CSSCode F ι ρX ρZ) : ℝ :=
  (Q.logicalQubits : ℝ) / (Fintype.card ι : ℝ)

/-- Definitional formula for `cssRate`. -/
theorem cssRate_def {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]
    (Q : TauCeti.CSSCode F ι ρX ρZ) :
    cssRate Q = (Q.logicalQubits : ℝ) / (Fintype.card ι : ℝ) :=
  rfl

/-- Relative minimum distance of a CSS quantum code: `minDist / length`. -/
noncomputable def cssRelMinDist [DecidableEq F] {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]
    (Q : TauCeti.CSSCode F ι ρX ρZ) : ℝ :=
  (Q.minDist : ℝ) / (Fintype.card ι : ℝ)

/-- Definitional formula for `cssRelMinDist`. -/
theorem cssRelMinDist_def [DecidableEq F] {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]
    (Q : TauCeti.CSSCode F ι ρX ρZ) :
    cssRelMinDist Q = (Q.minDist : ℝ) / (Fintype.card ι : ℝ) :=
  rfl

/-- Rate of `rmCode r m`. -/
theorem codeRate_rmCode (r m : ℕ) :
    codeRate (rmCode r m) =
      (∑ i ∈ Finset.range (r + 1), m.choose i : ℝ) / (2 : ℝ) ^ m := by
  rw [codeRate_def, finrank_rmCode r m, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  push_cast
  rfl

/-- Relative minimum distance of `rmCode r m` for `r ≤ m`. -/
theorem relMinDist_rmCode {r m : ℕ} (hrm : r ≤ m) :
    relMinDist (rmCode r m) = (2 : ℝ) ^ (-(r : ℤ)) := by
  rw [relMinDist_def, hammingMinDist_rmCode hrm, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  push_cast
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  omega

/-- Relative minimum distance of `rmCode r m` for arbitrary `r, m : ℕ`. -/
theorem relMinDist_rmCode_eq_zpow_min (r m : ℕ) :
    relMinDist (rmCode r m) = (2 : ℝ) ^ (-((min r m : ℕ) : ℤ)) := by
  rw [← rmCode_min r m]
  exact relMinDist_rmCode (Nat.min_le_right r m)

end RatesAndDistances

end Papers.arxiv_2305_06423
