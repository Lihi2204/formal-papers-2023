module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Saito, Stefan C. Schonsheck, Eugene
   Shvarts, "Multiscale Hodge Scattering Networks for Data Analysis", arXiv:2311.10270 (v6),
   https://arxiv.org/abs/2311.10270, DOI: https://doi.org/10.1016/j.acha.2026.101876. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10270.MultiscaleDict
public import PaperLib.Analysis.InnerProductSpace.FiniteFrame

/-!
# Multiscale Hodge Scattering Transform, Tight Frames, Non-expansiveness, and Invariance

Formalizes Sections 3 and 4 (plus signal constructions and feature counts of Sections 5–7) of
Saito, Schonsheck, and Shvarts (`arXiv:2311.10270v6`):
- Weighted inner product `⟨f, g⟩_w` and weighted norm `‖f‖_w` (`main.tex:344`).
- Global-pooling and local-pooling Multiscale Hodge Scattering Transform operators `S^0`, `S^1`,
  `S^2`, `S^m`, layer operator `Ŝ^1(j, q)`, and local-pooling transform `S^m_j`
  (`\label{eq:s01}`, `\label{eq:s2}`, `\label{eq:sm}`, `\label{eq:nest}`, `\label{eq:localstc}`).
- Feature-count formulas for global pooling, no pooling, and local pooling (`main.tex:284-302`).
- Remark 1 (Tight Frames, `main.tex:351-357`) and bridge to `FiniteFrame.IsTight`.
- Theorem 1 (Non-expansive Operation, `main.tex:364-438`) for both global pooling and local
  pooling at `q = 1`, for first-order and arbitrary `m`-th-order transforms.
- Theorem 2 (Invariance and Equivariance, `main.tex:451-498`) under group actions preserving the
  weighted inner product (including permutations of `κ`-simplices), for both global and local
  pooling.
- Explicit Sections 5–7 signal constructions (`[f_0]`, `[f_κ]`, edge/simplex geometric features).

## Main declarations

- `Papers.«arxiv-2311.10270».weightedInner`, `Papers.«arxiv-2311.10270».weightedNorm`: weighted
  inner product `⟨f, g⟩_w` and `ℓ²`-norm `‖f‖_w` on `α → ℝ`.
- `Papers.«arxiv-2311.10270».mhstLayer`, `Papers.«arxiv-2311.10270».mhstZero`,
  `Papers.«arxiv-2311.10270».mhstFirst`, `Papers.«arxiv-2311.10270».mhstOrder`,
  `Papers.«arxiv-2311.10270».mhstLocal`: MHST operators (`\label{eq:s01}`–`\label{eq:localstc}`).
- `Papers.«arxiv-2311.10270».mhst_tight_frame`,
  `Papers.«arxiv-2311.10270».finiteFrame_isTight_stackedONB`: Remark 1 (Tight Frames).
- `Papers.«arxiv-2311.10270».mhstFirst_nonexpansive`,
  `Papers.«arxiv-2311.10270».mhstLocal_nonexpansive`,
  `Papers.«arxiv-2311.10270».mhstOrder_nonexpansive`: Theorem 1 (Non-expansive Operation).
- `Papers.«arxiv-2311.10270».mhst_permutation_invariant`,
  `Papers.«arxiv-2311.10270».mhstLocal_equivariant`: Theorem 2 (Invariance and Equivariance).
- `Papers.«arxiv-2311.10270».simplexAvgSignal`,
  `Papers.«arxiv-2311.10270».globalPoolFeatureCount_eq`,
  `Papers.«arxiv-2311.10270».localPoolFeatureCount_comm`: Sections 5–7 signal & count formulas.

## Source correspondence

- `main.tex`, Section 3 (`L214-L326`, `\label{sec:local}`,
  `\label{eq:s01}`, `\label{eq:s2}`, `\label{eq:sm}`, `\label{eq:nest}`, `\label{eq:localstc}`):
  `mhstLayer`, `mhstZero`, `mhstFirst`, `mhstOrder`, `mhstLocal`, feature count identities.
- `main.tex`, Section 4 (`L328-L498`):
  - Remark 1 (`L351-L357`): `mhst_tight_frame`, `finiteFrame_isTight_stackedONB`.
  - Theorem 1 (`L364-L438`): `mhstFirst_nonexpansive`, `mhstLocal_nonexpansive`,
    `mhstOrder_nonexpansive`.
  - Theorem 2 (`L451-L498`): `mhst_permutation_invariant`, `mhstLocal_equivariant`.
- `main.tex`, Sections 5–7 (`L516-L531`): `simplexAvgSignal`.
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators

universe u

namespace Papers.arxiv_2311_10270

/-! ### 1. Weighted Inner Product, Weighted Norm, and Remark 1 (Tight Frames) -/

section WeightedInnerAndFrames

/-- Weighted inner product `⟨f, g⟩_w = ∑ σ, f σ * g σ * w σ` (`main.tex:344`). -/
def weightedInner {α : Type u} [Fintype α] (w f g : α → ℝ) : ℝ :=
  ∑ σ : α, f σ * g σ * w σ

/-- Weighted `ℓ²`-norm `‖f‖_w = √⟨f, f⟩_w` (`main.tex:344`). -/
def weightedNorm {α : Type u} [Fintype α] (w f : α → ℝ) : ℝ :=
  Real.sqrt (weightedInner w f f)

/-- `weightedInner w f f` is nonnegative when `w` is nonnegative. -/
theorem weightedInner_self_nonneg {α : Type u} [Fintype α] {w : α → ℝ}
    (hw : ∀ σ, 0 ≤ w σ) (f : α → ℝ) :
    0 ≤ weightedInner w f f :=
  Finset.sum_nonneg fun σ _ ↦ mul_nonneg (mul_self_nonneg (f σ)) (hw σ)

/-- Squared weighted norm equals `weightedInner w f f` when `w ≥ 0`. -/
theorem weightedNorm_sq {α : Type u} [Fintype α] {w : α → ℝ}
    (hw : ∀ σ, 0 ≤ w σ) (f : α → ℝ) :
    weightedNorm w f ^ 2 = weightedInner w f f :=
  Real.sq_sqrt (weightedInner_self_nonneg hw f)

/-- Unit weights `w ≡ 1` recover the standard Euclidean inner product on `EuclideanSpace ℝ α`. -/
theorem weightedInner_ones_eq_inner {α : Type u} [Fintype α] (f g : EuclideanSpace ℝ α) :
    weightedInner (fun _ ↦ (1 : ℝ)) f g = ⟪f, g⟫_ℝ := by
  rw [weightedInner, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- Cauchy–Schwarz inequality for `weightedInner w`:
`|⟨f, g⟩_w| ≤ ‖f‖_w * ‖g‖_w` whenever `w ≥ 0`. -/
theorem abs_weightedInner_le {α : Type u} [Fintype α] {w : α → ℝ}
    (hw : ∀ σ, 0 ≤ w σ) (f g : α → ℝ) :
    |weightedInner w f g| ≤ weightedNorm w f * weightedNorm w g := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun σ ↦ f σ * Real.sqrt (w σ)) (fun σ ↦ g σ * Real.sqrt (w σ))
  have hfg : ∑ σ : α, (f σ * Real.sqrt (w σ)) * (g σ * Real.sqrt (w σ)) = weightedInner w f g := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    calc (f σ * Real.sqrt (w σ)) * (g σ * Real.sqrt (w σ))
        = f σ * g σ * (Real.sqrt (w σ) * Real.sqrt (w σ)) := by ring
      _ = f σ * g σ * w σ := by rw [Real.mul_self_sqrt (hw σ)]
  have hff : ∑ σ : α, (f σ * Real.sqrt (w σ)) ^ 2 = weightedInner w f f := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw σ)]; ring
  have hgg : ∑ σ : α, (g σ * Real.sqrt (w σ)) ^ 2 = weightedInner w g g := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw σ)]; ring
  rw [hfg, hff, hgg] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (weightedInner_self_nonneg hw f)] at hsqrt
  exact hsqrt

/-- Weighted orthonormal basis on `(α → ℝ)` with respect to `⟨·, ·⟩_w`: rows `{φ_i}` satisfy
`⟨φ_i, φ_j⟩_w = δ_{ij}` and the Parseval identity `∑ i, ⟨φ_i, f⟩_w ^ 2 = ‖f‖_w ^ 2`. -/
structure WeightedONB {α : Type u} [Fintype α] [DecidableEq α] (w : α → ℝ) where
  /-- Basis row vector `row i : α → ℝ` for index `i : α`. -/
  row : α → (α → ℝ)
  /-- Orthonormality with respect to `⟨·, ·⟩_w`. -/
  orthonormal : ∀ i j : α, weightedInner w (row i) (row j) = if i = j then 1 else 0
  /-- Parseval identity with respect to `‖·‖_w`. -/
  parseval : ∀ f : α → ℝ, ∑ i : α, weightedInner w (row i) f ^ 2 = weightedInner w f f

/-- Any `OrthonormalBasis α ℝ (EuclideanSpace ℝ α)` induces a `WeightedONB (fun _ ↦ 1)`. -/
def WeightedONB.ofOrthonormalBasis {α : Type u} [Fintype α] [DecidableEq α]
    (b : OrthonormalBasis α ℝ (EuclideanSpace ℝ α)) :
    WeightedONB (fun _ : α ↦ (1 : ℝ)) where
  row i σ := b i σ
  orthonormal i j := by
    change weightedInner (fun _ ↦ 1) (b i) (b j) = if i = j then 1 else 0
    rw [weightedInner_ones_eq_inner]
    by_cases h : i = j
    · subst h; simp [b.orthonormal.1]
    · simp [h, b.orthonormal.2 h]
  parseval f := by
    let flp : EuclideanSpace ℝ α := WithLp.toLp 2 f
    have hparseval := b.sum_sq_norm_inner_right flp
    have hflp : ‖flp‖ ^ 2 = weightedInner (fun _ ↦ 1) flp flp := by
      rw [← real_inner_self_eq_norm_sq, weightedInner_ones_eq_inner]
    rw [hflp] at hparseval
    convert hparseval using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : weightedInner (fun _ ↦ 1) (b i) flp = ⟪b i, flp⟫_ℝ :=
      weightedInner_ones_eq_inner (b i) flp
    rw [hi, Real.norm_eq_abs, sq_abs]

/-- **Remark 1** (Tight Frames, `main.tex:351-357`):
If `W f = (Φ^j f)_{j = 0}^J` stacks `J + 1` weighted orthonormal bases with respect to `w ≥ 0`,
then `‖f‖_w^2 ≤ ∑_{j = 0}^J ‖Φ^j f‖_2^2 = (J + 1) * ‖f‖_w^2`. -/
theorem mhst_tight_frame {α : Type u} [Fintype α] [DecidableEq α] {w : α → ℝ}
    (hw : ∀ σ, 0 ≤ w σ) (Φ : ℕ → WeightedONB w) (J : ℕ) (f : α → ℝ) :
    weightedNorm w f ^ 2 ≤
        ∑ j ∈ Finset.range (J + 1), ∑ i : α, weightedInner w ((Φ j).row i) f ^ 2 ∧
      ∑ j ∈ Finset.range (J + 1), ∑ i : α, weightedInner w ((Φ j).row i) f ^ 2 =
        ((J + 1 : ℕ) : ℝ) * weightedNorm w f ^ 2 := by
  have hsum : ∑ j ∈ Finset.range (J + 1), ∑ i : α, weightedInner w ((Φ j).row i) f ^ 2 =
      ((J + 1 : ℕ) : ℝ) * weightedNorm w f ^ 2 := by
    simp_rw [fun j ↦ (Φ j).parseval f, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      weightedNorm_sq hw f]
  refine ⟨?_, hsum⟩
  rw [hsum]
  have h1 : (1 : ℝ) ≤ (J + 1 : ℕ) := by norm_cast; omega
  nlinarith [weightedInner_self_nonneg hw f, weightedNorm_sq hw f]

/-- Bridge to `PaperLib.Analysis.InnerProductSpace.FiniteFrame`: the stacked dictionary of
`J + 1` orthonormal bases on `EuclideanSpace ℝ α` forms a tight frame (`FiniteFrame.IsTight`)
with frame constant `A = (J + 1 : ℝ)`. -/
theorem finiteFrame_isTight_stackedONB {α : Type u} [Fintype α] [DecidableEq α]
    (D : MultiscaleONBDictionary α) :
    FiniteFrame.IsTight ℝ ((D.maxScale + 1 : ℕ) : ℝ)
      (fun p : Fin (D.maxScale + 1) × α ↦ D.basis p.1 p.2) := by
  rw [FiniteFrame.isTight_iff]
  refine ⟨by positivity, fun f ↦ ?_⟩
  calc ∑ p : Fin (D.maxScale + 1) × α, ‖⟪D.basis p.1 p.2, f⟫_ℝ‖ ^ 2
      = ∑ j : Fin (D.maxScale + 1), ∑ i : α, ‖⟪D.basis j i, f⟫_ℝ‖ ^ 2 :=
        Fintype.sum_prod_type _
    _ = ∑ _j : Fin (D.maxScale + 1), ‖f‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ (D.basis j).sum_sq_norm_inner_right f
    _ = ((D.maxScale + 1 : ℕ) : ℝ) * ‖f‖ ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]

end WeightedInnerAndFrames

/-! ### 2. Multiscale Hodge Scattering Transform & Pooling (Section 3, `eq:s01`–`eq:localstc`) -/

section ScatteringOperators

/-- Pointwise modulus-power operator `|f|^q` (`main.tex:225`). -/
def pointwiseAbsPow {α : Type u} (q : ℕ) (f : α → ℝ) : α → ℝ :=
  fun i ↦ |f i| ^ q

/-- Layer operator `Ŝ^1(j, q) f = |Φ^j f|^q` (`main.tex:251`). -/
def mhstLayer {α : Type u} [Fintype α] [DecidableEq α] {w : α → ℝ} (Φ : ℕ → WeightedONB w)
    (j q : ℕ) (f : α → ℝ) : α → ℝ :=
  fun i ↦ |weightedInner w ((Φ j).row i) f| ^ q

/-- Zeroth-order global-pooling scattering coefficient `S^0(q) f = (1 / n) ∑_i [f]_i^q`
(`main.tex:230`, `\label{eq:s01}`). -/
def mhstZero {α : Type u} [Fintype α] (q : ℕ) (f : α → ℝ) : ℝ :=
  (∑ i : α, f i ^ q) / (Fintype.card α : ℝ)

/-- First-order global-pooling scattering coefficient `S^1(q, j) f = (1 / n) ∑_i |[Φ^j f]_i|^q`
(`main.tex:230`, `\label{eq:s01}`). -/
def mhstFirst {α : Type u} [Fintype α] [DecidableEq α] {w : α → ℝ} (Φ : ℕ → WeightedONB w)
    (q j : ℕ) (f : α → ℝ) : ℝ :=
  mhstZero q (mhstLayer Φ j 1 f)

/-- Iterated modulus-transform cascade `f ↦ Ŝ^1(j^(m), 1) ⋯ Ŝ^1(j^(1), 1) f`
(`main.tex:242, 256`). -/
def mhstCascade {α : Type u} [Fintype α] [DecidableEq α] {w : α → ℝ} (Φ : ℕ → WeightedONB w) :
    List ℕ → (α → ℝ) → (α → ℝ)
  | [], f => f
  | j :: js, f => mhstCascade Φ js (mhstLayer Φ j 1 f)

/-- `m`-th-order global-pooling scattering coefficient
`S^m(q, j^(1), ..., j^(m)) f = S^0(q) (Ŝ^1(j^(m), 1) ⋯ Ŝ^1(j^(1), 1) f)`
(`main.tex:242, 256`, `\label{eq:sm}`, `\label{eq:nest}`). -/
def mhstOrder {α : Type u} [Fintype α] [DecidableEq α] {w : α → ℝ} (Φ : ℕ → WeightedONB w)
    (q : ℕ) (js : List ℕ) (f : α → ℝ) : ℝ :=
  mhstZero q (mhstCascade Φ js f)

/-- Nested identity `\label{eq:nest}`: appending a final scale `j` applies `S^1` after the
cascade (for `q = 1`, `mhstOrder Φ 1 (js ++ [j]) f = mhstFirst Φ 1 j (mhstCascade Φ js f)`). -/
theorem mhstOrder_append_singleton {α : Type u} [Fintype α] [DecidableEq α] {w : α → ℝ}
    (Φ : ℕ → WeightedONB w) (q : ℕ) (js : List ℕ) (j : ℕ) (f : α → ℝ) :
    mhstOrder Φ q (js ++ [j]) f = mhstZero q (mhstLayer Φ j 1 (mhstCascade Φ js f)) := by
  induction js generalizing f with
  | nil => rfl
  | cons a as ih =>
      simp only [List.cons_append, mhstOrder, mhstCascade]
      exact ih (mhstLayer Φ a 1 f)

/-- Second-order scattering coefficient `S^2(q, j, j') f` (`\label{eq:s2}`) agrees with
`mhstOrder Φ q [j, j'] f`. -/
theorem mhstOrder_two {α : Type u} [Fintype α] [DecidableEq α] {w : α → ℝ}
    (Φ : ℕ → WeightedONB w) (q j j' : ℕ) (f : α → ℝ) :
    mhstOrder Φ q [j, j'] f =
      (∑ i : α, (|weightedInner w ((Φ j').row i) (mhstLayer Φ j 1 f)|) ^ q) /
        (Fintype.card α : ℝ) := by
  simp [mhstOrder, mhstCascade, mhstZero, mhstLayer, pow_one]

/-- Local-pooling scattering operator `S^m_j(q, j^(1), ..., j^(m)) f` (`main.tex:311`,
`\label{eq:localstc}`): produces one average per region `C^j_k` of a hierarchical tree `T` at
scale `j` (partition level `p = T.pmax - j`). -/
def mhstLocal {α : Type u} [Fintype α] [DecidableEq α] {w : α → ℝ}
    (T : HierarchicalBipartitionTree α) (Φ : ℕ → WeightedONB w)
    (j q : ℕ) (js : List ℕ) (f : α → ℝ) (k : ℕ) : ℝ :=
  let R := T.region (T.levelOfScale j) k
  (∑ i ∈ R, mhstCascade Φ js f i ^ q) / (R.card : ℝ)

/-- Feature count under global pooling (`main.tex:285`):
`Q * ∑ m ∈ Finset.range (M + 1), (J + 1).choose m`. -/
def globalPoolFeatureCount (Q M J : ℕ) : ℕ :=
  Q * ∑ m ∈ Finset.range (M + 1), (J + 1).choose m

/-- Feature count under no pooling (`main.tex:288`): `n * globalPoolFeatureCount Q M J`. -/
def noPoolFeatureCount (n Q M J : ℕ) : ℕ :=
  Q * n * ∑ m ∈ Finset.range (M + 1), (J + 1).choose m

/-- Feature count under local pooling (`main.tex:299`):
`Q * (1 + ∑ m ∈ Finset.range M, ∑ j ∈ Finset.Icc m J, j.choose m * K j)`. -/
def localPoolFeatureCount (K : ℕ → ℕ) (Q M J : ℕ) : ℕ :=
  Q * (1 + ∑ m ∈ Finset.range M, ∑ j ∈ Finset.Icc m J, j.choose m * K j)

/-- Summation-order swap identity from `main.tex:299`:
`localPoolFeatureCount K Q M J` equals
`Q * (1 + ∑ j ∈ Finset.range (J + 1), (∑ m ∈ Finset.range M, j.choose m) * K j)`. -/
theorem localPoolFeatureCount_comm (K : ℕ → ℕ) (Q M J : ℕ) :
    localPoolFeatureCount K Q M J =
      Q * (1 + ∑ j ∈ Finset.range (J + 1), (∑ m ∈ Finset.range M, j.choose m) * K j) := by
  unfold localPoolFeatureCount
  congr 2
  have h1 : ∀ m : ℕ, ∑ j ∈ Finset.Icc m J, j.choose m * K j =
      ∑ j ∈ Finset.range (J + 1), (if m ≤ j then j.choose m * K j else 0) := by
    intro m
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    omega
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hmj : m ≤ j
  · simp [hmj]
  · simp only [hmj, ↓reduceIte]
    have h0 : j.choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]

/-- When `K j ≡ 1` and `M ≤ J + 1`, `localPoolFeatureCount (fun _ ↦ 1) Q M J` recovers
`globalPoolFeatureCount Q M J` via the hockey-stick identity `∑_{j=m}^J C(j, m) = C(J + 1, m + 1)`
(`main.tex:300-301`; notice that for `M > J + 1`, the extra `m ≥ J + 1` summands on both sides
are zero, except at `m = J + 1` where `C(J + 1, J + 1) = 1` vs `0` in `range M` on the LHS). -/
theorem localPoolFeatureCount_const_one (Q M J : ℕ) (hM : M ≤ J + 1) :
    localPoolFeatureCount (fun _ ↦ 1) Q M J = globalPoolFeatureCount Q M J := by
  unfold localPoolFeatureCount globalPoolFeatureCount
  congr 1
  have hhockey : ∀ K m : ℕ, m ≤ K → ∑ j ∈ Finset.Icc m K, j.choose m = (K + 1).choose (m + 1) := by
    intro K
    induction K with
    | zero =>
        intro m hmK
        have hm0 : m = 0 := by omega
        subst hm0; simp
    | succ K' ih =>
        intro m hmK
        by_cases hm : m ≤ K'
        · have hIcc : Finset.Icc m (K' + 1) = insert (K' + 1) (Finset.Icc m K') := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : K' + 1 ∉ Finset.Icc m K' := by simp
          rw [hIcc, Finset.sum_insert hnot, ih m hm, add_comm ((K' + 1).choose m),
            Nat.choose_succ_succ (K' + 1) m]
          ring
        · have hm_eq : m = K' + 1 := by omega
          subst hm_eq
          have hIcc : Finset.Icc (K' + 1) (K' + 1) = {K' + 1} := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
          rw [hIcc]
          simp
  have hsum : ∑ m ∈ Finset.range M, ∑ j ∈ Finset.Icc m J, j.choose m * 1 =
      ∑ m ∈ Finset.range M, (J + 1).choose (m + 1) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < M := Finset.mem_range.mp hm
    simp [hhockey J m (by omega)]
  rw [hsum, Finset.sum_range_succ', Nat.choose_zero_right, add_comm]

end ScatteringOperators

/-! ### 3. Theorem 1: Non-expansive Operation (Section 4, `main.tex:364-438`) -/

section Nonexpansive

/-- **Layer non-expansiveness in weighted norm** (`main.tex:405-427`):
Given a weighted orthonormal basis `Φ j` w.r.t. `⟨·, ·⟩_w` (`w ≥ 0`), for each component `i` and
for the global average `S^1(1, j)`,
`|S^1(1, j) f₁ - S^1(1, j) f₂| ≤ ‖f₁ - f₂‖_w`. -/
theorem mhstFirst_nonexpansive {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
    {w : α → ℝ} (hw : ∀ σ, 0 ≤ w σ) (Φ : ℕ → WeightedONB w) (j : ℕ) (f₁ f₂ : α → ℝ) :
    |mhstFirst Φ 1 j f₁ - mhstFirst Φ 1 j f₂| ≤ weightedNorm w (f₁ - f₂) := by
  have hn_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ i : α,
      |(|weightedInner w ((Φ j).row i) f₁| - |weightedInner w ((Φ j).row i) f₂|)| ≤
        weightedNorm w (f₁ - f₂) := by
    intro i
    have htri : |(|weightedInner w ((Φ j).row i) f₁| - |weightedInner w ((Φ j).row i) f₂|)| ≤
        |weightedInner w ((Φ j).row i) f₁ - weightedInner w ((Φ j).row i) f₂| :=
      abs_abs_sub_abs_le _ _
    have hlin : weightedInner w ((Φ j).row i) f₁ - weightedInner w ((Φ j).row i) f₂ =
        weightedInner w ((Φ j).row i) (f₁ - f₂) := by
      simp only [weightedInner, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp [Pi.sub_apply]; ring
    have hcs : |weightedInner w ((Φ j).row i) (f₁ - f₂)| ≤
        weightedNorm w ((Φ j).row i) * weightedNorm w (f₁ - f₂) :=
      abs_weightedInner_le hw ((Φ j).row i) (f₁ - f₂)
    have hunit : weightedNorm w ((Φ j).row i) = 1 := by
      rw [weightedNorm, (Φ j).orthonormal i i]
      simp
    rw [hlin] at htri
    calc |(|weightedInner w ((Φ j).row i) f₁| - |weightedInner w ((Φ j).row i) f₂|)|
        ≤ |weightedInner w ((Φ j).row i) (f₁ - f₂)| := htri
      _ ≤ weightedNorm w ((Φ j).row i) * weightedNorm w (f₁ - f₂) := hcs
      _ = weightedNorm w (f₁ - f₂) := by rw [hunit, one_mul]
  rw [mhstFirst, mhstZero]
  change |(∑ i : α, mhstLayer Φ j 1 f₁ i ^ 1) / (Fintype.card α : ℝ) -
      (∑ i : α, mhstLayer Φ j 1 f₂ i ^ 1) / (Fintype.card α : ℝ)| ≤ weightedNorm w (f₁ - f₂)
  simp only [pow_one, mhstLayer, ← sub_div, abs_div, abs_of_pos hn_pos,
    ← Finset.sum_sub_distrib]
  rw [div_le_iff₀ hn_pos]
  calc |∑ i : α, (|weightedInner w ((Φ j).row i) f₁| - |weightedInner w ((Φ j).row i) f₂|)|
      ≤ ∑ i : α, |(|weightedInner w ((Φ j).row i) f₁| -
          |weightedInner w ((Φ j).row i) f₂|)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : α, weightedNorm w (f₁ - f₂) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = weightedNorm w (f₁ - f₂) * Fintype.card α := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Pointwise layer non-expansiveness in `ℓ²`: for any `OrthonormalBasis α ℝ (EuclideanSpace ℝ α)`
(i.e., `w ≡ 1`), `‖mhstLayer Φ j 1 f₁ - mhstLayer Φ j 1 f₂‖ ≤ ‖f₁ - f₂‖` in `EuclideanSpace ℝ α`.
This is the inductive contractivity step (`main.tex:429-436`) allowing induction on order `m`. -/
theorem norm_mhstLayer_sub_le {α : Type u} [Fintype α] [DecidableEq α]
    (D : MultiscaleONBDictionary α) (j : ℕ) (f₁ f₂ : EuclideanSpace ℝ α) :
    ‖WithLp.toLp 2 (mhstLayer (fun k ↦ WeightedONB.ofOrthonormalBasis (D.basis k)) j 1 f₁) -
      WithLp.toLp 2 (mhstLayer (fun k ↦ WeightedONB.ofOrthonormalBasis (D.basis k)) j 1 f₂)‖ ≤
        ‖f₁ - f₂‖ := by
  let Φ := fun k ↦ WeightedONB.ofOrthonormalBasis (D.basis k)
  let v₁ : EuclideanSpace ℝ α := WithLp.toLp 2 (mhstLayer Φ j 1 f₁)
  let v₂ : EuclideanSpace ℝ α := WithLp.toLp 2 (mhstLayer Φ j 1 f₂)
  have hsq : ‖v₁ - v₂‖ ^ 2 ≤ ‖f₁ - f₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : α, ‖v₁ i - v₂ i‖ ^ 2
        = ∑ i : α, (|⟪D.basis j i, f₁⟫_ℝ| - |⟪D.basis j i, f₂⟫_ℝ|) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [v₁, v₂, mhstLayer, pow_one, Real.norm_eq_abs, sq_abs]
          change (|weightedInner (fun _ ↦ 1) (D.basis j i) f₁| -
              |weightedInner (fun _ ↦ 1) (D.basis j i) f₂|) ^ 2 = _
          rw [weightedInner_ones_eq_inner (D.basis j i) f₁,
            weightedInner_ones_eq_inner (D.basis j i) f₂]
      _ ≤ ∑ i : α, (⟪D.basis j i, f₁ - f₂⟫_ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have htri : |(|⟪D.basis j i, f₁⟫_ℝ| - |⟪D.basis j i, f₂⟫_ℝ|)| ≤
              |⟪D.basis j i, f₁ - f₂⟫_ℝ| := by
            rw [inner_sub_right]
            exact abs_abs_sub_abs_le _ _
          nlinarith [sq_abs (|⟪D.basis j i, f₁⟫_ℝ| - |⟪D.basis j i, f₂⟫_ℝ|),
            sq_abs (⟪D.basis j i, f₁ - f₂⟫_ℝ),
            sq_nonneg (|⟪D.basis j i, f₁⟫_ℝ| - |⟪D.basis j i, f₂⟫_ℝ|),
            abs_nonneg (|⟪D.basis j i, f₁⟫_ℝ| - |⟪D.basis j i, f₂⟫_ℝ|),
            abs_nonneg ⟪D.basis j i, f₁ - f₂⟫_ℝ]
      _ = ‖f₁ - f₂‖ ^ 2 := by
          have hp := (D.basis j).sum_sq_norm_inner_right (f₁ - f₂)
          simpa [Real.norm_eq_abs, sq_abs] using hp
  nlinarith [norm_nonneg (v₁ - v₂), norm_nonneg (f₁ - f₂)]

private theorem norm_mhstCascade_sub_le {α : Type u} [Fintype α] [DecidableEq α]
    (D : MultiscaleONBDictionary α) (ls : List ℕ) (g₁ g₂ : EuclideanSpace ℝ α) :
    ‖WithLp.toLp 2
        (mhstCascade (fun k ↦ WeightedONB.ofOrthonormalBasis (D.basis k)) ls g₁) -
      WithLp.toLp 2
        (mhstCascade (fun k ↦ WeightedONB.ofOrthonormalBasis (D.basis k)) ls g₂)‖ ≤
      ‖g₁ - g₂‖ := by
  let Φ := fun k ↦ WeightedONB.ofOrthonormalBasis (D.basis k)
  induction ls generalizing g₁ g₂ with
  | nil => rfl
  | cons j rest ih =>
      have hstep := norm_mhstLayer_sub_le D j g₁ g₂
      exact (ih (WithLp.toLp 2 (mhstLayer Φ j 1 g₁))
        (WithLp.toLp 2 (mhstLayer Φ j 1 g₂))).trans hstep

/-- **Theorem 1 (General order `m` global pooling, `main.tex:364-436`)**:
For any scale sequence `js` and any `f₁, f₂ : EuclideanSpace ℝ α`,
`|mhstOrder Φ 1 js f₁ - mhstOrder Φ 1 js f₂| ≤ ‖f₁ - f₂‖ / √|α| ≤ ‖f₁ - f₂‖`
(the average of differences is bounded by `‖f₁ - f₂‖ / √|α| ≤ ‖f₁ - f₂‖`). -/
theorem mhstOrder_nonexpansive {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
    (D : MultiscaleONBDictionary α) (js : List ℕ) (f₁ f₂ : EuclideanSpace ℝ α) :
    |mhstOrder (fun k ↦ WeightedONB.ofOrthonormalBasis (D.basis k)) 1 js f₁ -
        mhstOrder (fun k ↦ WeightedONB.ofOrthonormalBasis (D.basis k)) 1 js f₂| ≤
      ‖f₁ - f₂‖ := by
  let Φ := fun k ↦ WeightedONB.ofOrthonormalBasis (D.basis k)
  have h0 := norm_mhstCascade_sub_le D js f₁ f₂
  set v₁ : α → ℝ := mhstCascade Φ js f₁
  set v₂ : α → ℝ := mhstCascade Φ js f₂
  have hn_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ge1 : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |v₁ i - v₂ i|)
  have hsum1 : ∑ _i : α, (1 : ℝ) ^ 2 = (Fintype.card α : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsum2 : ∑ i : α, |v₁ i - v₂ i| ^ 2 =
      ‖WithLp.toLp 2 v₁ - WithLp.toLp 2 v₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsum1, hsum2] at hcs
  simp_rw [one_mul] at hcs
  have hsum_abs : ∑ i : α, |v₁ i - v₂ i| ≤
      Real.sqrt (Fintype.card α : ℝ) * ‖WithLp.toLp 2 v₁ - WithLp.toLp 2 v₂‖ := by
    have hnn : 0 ≤ ∑ i : α, |v₁ i - v₂ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    calc ∑ i : α, |v₁ i - v₂ i|
        = Real.sqrt ((∑ i : α, |v₁ i - v₂ i|) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt ((Fintype.card α : ℝ) * ‖WithLp.toLp 2 v₁ - WithLp.toLp 2 v₂‖ ^ 2) :=
          Real.sqrt_le_sqrt hcs
      _ = Real.sqrt (Fintype.card α : ℝ) * ‖WithLp.toLp 2 v₁ - WithLp.toLp 2 v₂‖ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [mhstOrder, mhstZero]
  change |(∑ i : α, v₁ i ^ 1) / (Fintype.card α : ℝ) -
      (∑ i : α, v₂ i ^ 1) / (Fintype.card α : ℝ)| ≤ ‖f₁ - f₂‖
  simp only [pow_one, ← sub_div, abs_div, abs_of_pos hn_pos, ← Finset.sum_sub_distrib]
  rw [div_le_iff₀ hn_pos]
  calc |∑ i : α, (v₁ i - v₂ i)| ≤ ∑ i : α, |v₁ i - v₂ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ Real.sqrt (Fintype.card α : ℝ) * ‖WithLp.toLp 2 v₁ - WithLp.toLp 2 v₂‖ := hsum_abs
    _ ≤ Real.sqrt (Fintype.card α : ℝ) * ‖f₁ - f₂‖ :=
        mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg _)
    _ ≤ (Fintype.card α : ℝ) * ‖f₁ - f₂‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc Real.sqrt (Fintype.card α : ℝ)
            ≤ Real.sqrt ((Fintype.card α : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (le_self_pow₀ hn_ge1 (by omega : 2 ≠ 0))
          _ = (Fintype.card α : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
    _ = ‖f₁ - f₂‖ * (Fintype.card α : ℝ) := mul_comm _ _

/-- **Theorem 1 (Local-pooling non-expansiveness, `main.tex:372-375, 437`)**:
For any hierarchical tree `T`, scale `j`, region `k < T.numRegions (T.levelOfScale j)` (so
`C^p_k` is nonempty), and any `f₁, f₂ : EuclideanSpace ℝ α`, the local-pooling transform satisfies
`|mhstLocal T Φ j 1 js f₁ k - mhstLocal T Φ j 1 js f₂ k| ≤ ‖f₁ - f₂‖`. -/
theorem mhstLocal_nonexpansive {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) (D : MultiscaleONBDictionary α)
    {j k : ℕ} (hj : T.levelOfScale j ≤ T.pmax)
    (hk : k < T.numRegions (T.levelOfScale j))
    (js : List ℕ) (f₁ f₂ : EuclideanSpace ℝ α) :
    |mhstLocal T (fun m ↦ WeightedONB.ofOrthonormalBasis (D.basis m)) j 1 js f₁ k -
        mhstLocal T (fun m ↦ WeightedONB.ofOrthonormalBasis (D.basis m)) j 1 js f₂ k| ≤
      ‖f₁ - f₂‖ := by
  let Φ := fun m ↦ WeightedONB.ofOrthonormalBasis (D.basis m)
  have h0 := norm_mhstCascade_sub_le D js f₁ f₂
  set v₁ : α → ℝ := mhstCascade Φ js f₁
  set v₂ : α → ℝ := mhstCascade Φ js f₂
  set R := T.region (T.levelOfScale j) k
  have hR_pos : (0 : ℝ) < R.card := Nat.cast_pos.mpr (T.regionCard_pos hj hk)
  have hR_ge1 : (1 : ℝ) ≤ R.card := by exact_mod_cast T.regionCard_pos hj hk
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ ↦ (1 : ℝ)) (fun i ↦ |v₁ i - v₂ i|)
  have hsum1 : ∑ _i ∈ R, (1 : ℝ) ^ 2 = (R.card : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsum2 : ∑ i ∈ R, |v₁ i - v₂ i| ^ 2 ≤
      ‖WithLp.toLp 2 v₁ - WithLp.toLp 2 v₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_univ_sum_of_nonneg fun i ↦ ?_
    exact sq_nonneg _
  rw [hsum1] at hcs
  simp_rw [one_mul] at hcs
  have hsum_abs : ∑ i ∈ R, |v₁ i - v₂ i| ≤
      Real.sqrt (R.card : ℝ) * ‖WithLp.toLp 2 v₁ - WithLp.toLp 2 v₂‖ := by
    have hnn : 0 ≤ ∑ i ∈ R, |v₁ i - v₂ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    calc ∑ i ∈ R, |v₁ i - v₂ i|
        = Real.sqrt ((∑ i ∈ R, |v₁ i - v₂ i|) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt ((R.card : ℝ) * ∑ i ∈ R, |v₁ i - v₂ i| ^ 2) := Real.sqrt_le_sqrt hcs
      _ ≤ Real.sqrt ((R.card : ℝ) * ‖WithLp.toLp 2 v₁ - WithLp.toLp 2 v₂‖ ^ 2) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum2 (Nat.cast_nonneg _))
      _ = Real.sqrt (R.card : ℝ) * ‖WithLp.toLp 2 v₁ - WithLp.toLp 2 v₂‖ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  change |(∑ i ∈ R, v₁ i ^ 1) / (R.card : ℝ) - (∑ i ∈ R, v₂ i ^ 1) / (R.card : ℝ)| ≤ ‖f₁ - f₂‖
  simp only [pow_one, ← sub_div, abs_div, ← Finset.sum_sub_distrib, abs_of_pos hR_pos]
  rw [div_le_iff₀ hR_pos]
  calc |∑ i ∈ R, (v₁ i - v₂ i)| ≤ ∑ i ∈ R, |v₁ i - v₂ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ Real.sqrt (R.card : ℝ) * ‖WithLp.toLp 2 v₁ - WithLp.toLp 2 v₂‖ := hsum_abs
    _ ≤ Real.sqrt (R.card : ℝ) * ‖f₁ - f₂‖ :=
        mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg _)
    _ ≤ (R.card : ℝ) * ‖f₁ - f₂‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc Real.sqrt (R.card : ℝ)
            ≤ Real.sqrt ((R.card : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (le_self_pow₀ hR_ge1 (by omega : 2 ≠ 0))
          _ = (R.card : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
    _ = ‖f₁ - f₂‖ * (R.card : ℝ) := mul_comm _ _

/-- Furthermore, the `ℓ²` norm of the size-weighted local-pooling difference vector
`√(|C^j_k| / n) * (S^m_j f₁ k - S^m_j f₂ k)` over all regions `k < K^p` is bounded directly by
`‖f₁ - f₂‖`, matching `‖S_j f₁ - S_j f₂‖_w ≤ ‖f₁ - f₂‖_w` (`main.tex:374`). -/
theorem mhstLocal_l2_nonexpansive {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) (D : MultiscaleONBDictionary α)
    {j : ℕ} (hj : T.levelOfScale j ≤ T.pmax)
    (js : List ℕ) (f₁ f₂ : EuclideanSpace ℝ α) :
    ∑ k ∈ Finset.range (T.numRegions (T.levelOfScale j)),
      ((T.region (T.levelOfScale j) k).card : ℝ) *
        (mhstLocal T (fun m ↦ WeightedONB.ofOrthonormalBasis (D.basis m)) j 1 js f₁ k -
          mhstLocal T (fun m ↦ WeightedONB.ofOrthonormalBasis (D.basis m)) j 1 js f₂ k) ^ 2 ≤
      ‖f₁ - f₂‖ ^ 2 := by
  let Φ := fun m ↦ WeightedONB.ofOrthonormalBasis (D.basis m)
  have h0 := norm_mhstCascade_sub_le D js f₁ f₂
  set v₁ : α → ℝ := mhstCascade Φ js f₁
  set v₂ : α → ℝ := mhstCascade Φ js f₂
  have hper : ∀ k ∈ Finset.range (T.numRegions (T.levelOfScale j)),
      ((T.region (T.levelOfScale j) k).card : ℝ) *
        (mhstLocal T Φ j 1 js f₁ k - mhstLocal T Φ j 1 js f₂ k) ^ 2 ≤
      ∑ i ∈ T.region (T.levelOfScale j) k, (v₁ i - v₂ i) ^ 2 := by
    intro k hk
    have hk_lt : k < T.numRegions (T.levelOfScale j) := Finset.mem_range.mp hk
    set R := T.region (T.levelOfScale j) k
    have hR_pos : (0 : ℝ) < R.card := Nat.cast_pos.mpr (T.regionCard_pos hj hk_lt)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ ↦ (1 : ℝ)) (fun i ↦ v₁ i - v₂ i)
    have hsum1 : ∑ _i ∈ R, (1 : ℝ) ^ 2 = (R.card : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum1] at hcs
    simp_rw [one_mul] at hcs
    rw [mhstLocal, mhstLocal]
    simp only [pow_one, ← sub_div, ← Finset.sum_sub_distrib, div_pow]
    calc (R.card : ℝ) * ((∑ i ∈ R, (v₁ i - v₂ i)) ^ 2 / (R.card : ℝ) ^ 2)
        = (∑ i ∈ R, (v₁ i - v₂ i)) ^ 2 / (R.card : ℝ) := by field_simp [hR_pos.ne']
      _ ≤ ((R.card : ℝ) * ∑ i ∈ R, (v₁ i - v₂ i) ^ 2) / (R.card : ℝ) :=
          div_le_div_of_nonneg_right hcs hR_pos.le
      _ = ∑ i ∈ R, (v₁ i - v₂ i) ^ 2 := by field_simp [hR_pos.ne']
  have hdisj : Set.PairwiseDisjoint (Finset.range (T.numRegions (T.levelOfScale j)) : Set ℕ)
      (T.region (T.levelOfScale j)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    exact T.pairwise_disjoint _ hj k₁ (Finset.mem_range.mp hk₁) k₂ (Finset.mem_range.mp hk₂) hne
  calc ∑ k ∈ Finset.range (T.numRegions (T.levelOfScale j)),
        ((T.region (T.levelOfScale j) k).card : ℝ) *
          (mhstLocal T Φ j 1 js f₁ k - mhstLocal T Φ j 1 js f₂ k) ^ 2
      ≤ ∑ k ∈ Finset.range (T.numRegions (T.levelOfScale j)),
          ∑ i ∈ T.region (T.levelOfScale j) k, (v₁ i - v₂ i) ^ 2 :=
        Finset.sum_le_sum hper
    _ = ∑ i ∈ (Finset.range (T.levelOfScale j |> T.numRegions)).biUnion
          (T.region (T.levelOfScale j)), (v₁ i - v₂ i) ^ 2 :=
        (Finset.sum_biUnion hdisj).symm
    _ = ∑ i : α, (v₁ i - v₂ i) ^ 2 := by rw [T.biUnion_eq_univ _ hj]
    _ = ‖WithLp.toLp 2 v₁ - WithLp.toLp 2 v₂‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    _ ≤ ‖f₁ - f₂‖ ^ 2 := by
        exact sq_le_sq'
          (by linarith [norm_nonneg (WithLp.toLp 2 v₁ - WithLp.toLp 2 v₂), norm_nonneg (f₁ - f₂)])
          h0

end Nonexpansive

/-! ### 4. Theorem 2: Invariance and Equivariance (Section 4, `main.tex:451-498`) -/

section InvarianceAndEquivariance

/-- Group action `V_ξ f = f ∘ ξ` for `ξ : Equiv.Perm α` on the `κ`-simplices
(`main.tex:454-456`). We write `permAction ξ f σ = f (ξ σ)`. -/
def permAction {α : Type u} (ξ : Equiv.Perm α) (f : α → ℝ) : α → ℝ :=
  fun σ ↦ f (ξ σ)

/-- Conjugating a weighted ONB `Φ` by a permutation `ξ` (`Φ^[ξ]_i = V_ξ (Φ_i)`, `main.tex:483-485`)
produces a valid `WeightedONB (permAction ξ w)` whenever `ξ` acts on `w` as `w ∘ ξ`. -/
def WeightedONB.permConj {α : Type u} [Fintype α] [DecidableEq α] {w : α → ℝ}
    (Φ : WeightedONB w) (ξ : Equiv.Perm α) :
    WeightedONB (permAction ξ w) where
  row i := permAction ξ (Φ.row i)
  orthonormal i j := by
    have heq : weightedInner (permAction ξ w) (permAction ξ (Φ.row i)) (permAction ξ (Φ.row j)) =
        weightedInner w (Φ.row i) (Φ.row j) := by
      unfold weightedInner permAction
      exact Equiv.sum_comp ξ (fun σ ↦ Φ.row i σ * Φ.row j σ * w σ)
    rw [heq, Φ.orthonormal i j]
  parseval f := by
    have hin : ∀ i, weightedInner (permAction ξ w) (permAction ξ (Φ.row i)) f =
        weightedInner w (Φ.row i) (permAction ξ.symm f) := by
      intro i
      unfold weightedInner permAction
      rw [← Equiv.sum_comp ξ (fun τ ↦ Φ.row i τ * f (ξ.symm τ) * w τ)]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp
    simp_rw [hin]
    rw [Φ.parseval (permAction ξ.symm f)]
    unfold weightedInner permAction
    rw [← Equiv.sum_comp ξ (fun τ ↦ f (ξ.symm τ) * f (ξ.symm τ) * w τ)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp

/-- Conjugation of Laplacian `L_ξ = V_ξ ∘ L ∘ V_ξ⁻¹` preserves eigenvalues and maps
eigenvectors `φ` of `L` to eigenvectors `V_ξ φ` of `L_ξ` (`main.tex:469-479`). -/
theorem permAction_eigenvector {α : Type u} (L : (α → ℝ) →ₗ[ℝ] (α → ℝ))
    (ξ : Equiv.Perm α) (φ : α → ℝ) (lam : ℝ) (hφ : L φ = lam • φ) :
    let V : (α → ℝ) →ₗ[ℝ] (α → ℝ) :=
      { toFun := permAction ξ
        map_add' := fun f g ↦ by ext σ; simp [permAction]
        map_smul' := fun c f ↦ by ext σ; simp [permAction] }
    let Vinv : (α → ℝ) →ₗ[ℝ] (α → ℝ) :=
      { toFun := permAction ξ.symm
        map_add' := fun f g ↦ by ext σ; simp [permAction]
        map_smul' := fun c f ↦ by ext σ; simp [permAction] }
    (V.comp (L.comp Vinv)) (permAction ξ φ) = lam • permAction ξ φ := by
  intro V Vinv
  change permAction ξ (L (permAction ξ.symm (permAction ξ φ))) = lam • permAction ξ φ
  have hinv : permAction ξ.symm (permAction ξ φ) = φ := by
    ext σ; simp [permAction]
  rw [hinv, hφ]
  ext σ; simp [permAction]

/-- Equivariance of each layer `mhstLayer` under simplex permutation `ξ` (`main.tex:489-493`)
for row-wise conjugation `(Φ k).permConj ξ`. -/
theorem mhstLayer_permConj_eq {α : Type u} [Fintype α] [DecidableEq α] {w : α → ℝ}
    (Φ : ℕ → WeightedONB w) (ξ : Equiv.Perm α) (j q : ℕ) (f : α → ℝ) :
    mhstLayer (fun k ↦ (Φ k).permConj ξ) j q (permAction ξ f) =
      mhstLayer Φ j q f := by
  ext i
  simp only [mhstLayer, WeightedONB.permConj, weightedInner, permAction]
  congr 2
  exact Equiv.sum_comp ξ (fun σ ↦ (Φ j).row i σ * f σ * w σ)

/-- Row-and-column permutation-conjugated weighted ONB `row^[ξ] i = V_ξ (row (ξ i))`
(`main.tex:483-485`), giving strict layer equivariance `Ŝ^1_ξ (V_ξ f) = V_ξ (Ŝ^1 f)`. -/
def WeightedONB.permBiConj {α : Type u} [Fintype α] [DecidableEq α] {w : α → ℝ}
    (Φ : WeightedONB w) (ξ : Equiv.Perm α) :
    WeightedONB (permAction ξ w) where
  row i := permAction ξ (Φ.row (ξ i))
  orthonormal i j := by
    have heq : weightedInner (permAction ξ w) (permAction ξ (Φ.row (ξ i)))
        (permAction ξ (Φ.row (ξ j))) = weightedInner w (Φ.row (ξ i)) (Φ.row (ξ j)) := by
      unfold weightedInner permAction
      exact Equiv.sum_comp ξ (fun σ ↦ Φ.row (ξ i) σ * Φ.row (ξ j) σ * w σ)
    rw [heq, Φ.orthonormal (ξ i) (ξ j)]
    simp [ξ.apply_eq_iff_eq]
  parseval f := by
    have hin : ∀ i, weightedInner (permAction ξ w) (permAction ξ (Φ.row (ξ i))) f =
        weightedInner w (Φ.row (ξ i)) (permAction ξ.symm f) := by
      intro i
      unfold weightedInner permAction
      rw [← Equiv.sum_comp ξ (fun τ ↦ Φ.row (ξ i) τ * f (ξ.symm τ) * w τ)]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp
    simp_rw [hin]
    rw [Equiv.sum_comp ξ (fun r ↦ weightedInner w (Φ.row r) (permAction ξ.symm f) ^ 2),
      Φ.parseval (permAction ξ.symm f)]
    unfold weightedInner permAction
    rw [← Equiv.sum_comp ξ (fun τ ↦ f (ξ.symm τ) * f (ξ.symm τ) * w τ)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp

/-- Equivariance of `mhstCascade` under `permBiConj`:
`mhstCascade (fun k ↦ (Φ k).permBiConj ξ) js (permAction ξ f)` equals
`permAction ξ (mhstCascade Φ js f)`. -/
theorem mhstCascade_permBiConj {α : Type u} [Fintype α] [DecidableEq α] {w : α → ℝ}
    (Φ : ℕ → WeightedONB w) (ξ : Equiv.Perm α) (js : List ℕ) (f : α → ℝ) :
    mhstCascade (fun k ↦ (Φ k).permBiConj ξ) js (permAction ξ f) =
      permAction ξ (mhstCascade Φ js f) := by
  induction js generalizing f with
  | nil => rfl
  | cons j rest ih =>
      have hlayer : mhstLayer (fun k ↦ (Φ k).permBiConj ξ) j 1 (permAction ξ f) =
          permAction ξ (mhstLayer Φ j 1 f) := by
        ext i
        simp only [mhstLayer, WeightedONB.permBiConj, weightedInner, permAction]
        congr 2
        exact Equiv.sum_comp ξ (fun σ ↦ (Φ j).row (ξ i) σ * f σ * w σ)
      simp only [mhstCascade, hlayer]
      exact ih (mhstLayer Φ j 1 f)

/-- **Theorem 2 (Invariance of Global-Pooling MHST, `main.tex:460-462`)**:
For any permutation `ξ : Equiv.Perm α`, order `m` (`js : List ℕ`), moment `q : ℕ`, and signal
`f : α → ℝ`, `S^[ξ] (V_ξ f) = S f` for global pooling. -/
theorem mhst_permutation_invariant {α : Type u} [Fintype α] [DecidableEq α] {w : α → ℝ}
    (Φ : ℕ → WeightedONB w) (ξ : Equiv.Perm α) (q : ℕ) (js : List ℕ) (f : α → ℝ) :
    mhstOrder (fun k ↦ (Φ k).permBiConj ξ) q js (permAction ξ f) = mhstOrder Φ q js f := by
  rw [mhstOrder, mhstCascade_permBiConj, mhstOrder, mhstZero, mhstZero]
  congr 1
  exact Equiv.sum_comp ξ (fun σ ↦ mhstCascade Φ js f σ ^ q)

/-- Image of a hierarchical bipartition tree `T` under a simplex permutation `ξ : Equiv.Perm α`:
each region `C^p_k` maps to `ξ⁻¹(C^p_k)` (`(T.region p k).map ξ.symm.toEmbedding`) so
`σ ∈ C^[ξ, p]_k ↔ ξ σ ∈ C^p_k` (`main.tex:457, 496`). -/
def HierarchicalBipartitionTree.perm {α : Type u} [Fintype α] [DecidableEq α]
    (T : HierarchicalBipartitionTree α) (ξ : Equiv.Perm α) : HierarchicalBipartitionTree α where
  pmax := T.pmax
  numRegions := T.numRegions
  region p k := (T.region p k).map ξ.symm.toEmbedding
  region_nonempty p hp k hk :=
    let ⟨x, hx⟩ := T.region_nonempty p hp k hk
    ⟨ξ.symm x, Finset.mem_map_of_mem _ hx⟩
  numRegions_zero := T.numRegions_zero
  region_zero := by
    rw [T.region_zero]
    ext x
    simp
  numRegions_pmax := T.numRegions_pmax
  card_region_pmax k hk := by
    rw [Finset.card_map]
    exact T.card_region_pmax k hk
  pairwise_disjoint p hp k₁ hk₁ k₂ hk₂ hne := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨y₁, hy₁, hxy₁⟩
    rcases hx₂ with ⟨y₂, hy₂, hxy₂⟩
    have hxy : (ξ.symm : α → α) y₁ = (ξ.symm : α → α) y₂ := hxy₁.trans hxy₂.symm
    have hy : y₁ = y₂ := ξ.symm.injective hxy
    subst hy
    exact Finset.disjoint_left.mp (T.pairwise_disjoint p hp k₁ hk₁ k₂ hk₂ hne) hy₁ hy₂
  biUnion_eq_univ p hp := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_map, Equiv.coe_toEmbedding,
      Finset.mem_univ, iff_true]
    have hx : ξ x ∈ (Finset.range (T.numRegions p)).biUnion (T.region p) := by
      rw [T.biUnion_eq_univ p hp]; exact Finset.mem_univ _
    rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨k, hk, hmem⟩
    exact ⟨k, Finset.mem_range.mp hk, ξ x, hmem, ξ.symm_apply_apply x⟩
  child_subset_parent p hp k' hk' := by
    obtain ⟨k, hk, hsub⟩ := T.child_subset_parent p hp k' hk'
    exact ⟨k, hk, Finset.map_subset_map.mpr hsub⟩
  split_of_card_ge_two p hp k hk hcard := by
    rw [Finset.card_map] at hcard
    obtain ⟨k₁, hk₁, k₂, hk₂, hne, hsplit⟩ := T.split_of_card_ge_two p hp k hk hcard
    refine ⟨k₁, hk₁, k₂, hk₂, hne, ?_⟩
    rw [hsplit, Finset.map_union]

/-- **Theorem 2 (Invariance / Equivariance of Local-Pooling MHST, `main.tex:460-462, 496-498`)**:
For any permutation `ξ : Equiv.Perm α`, tree `T`, pooling scale `j`, region `k`, order `js`, and
signal `f`, `S_j^[ξ] (V_ξ f) = S_j f` per corresponding local region `ξ⁻¹(C^p_k)`. -/
theorem mhstLocal_equivariant {α : Type u} [Fintype α] [DecidableEq α] {w : α → ℝ}
    (T : HierarchicalBipartitionTree α) (Φ : ℕ → WeightedONB w) (ξ : Equiv.Perm α)
    (j q : ℕ) (js : List ℕ) (f : α → ℝ) (k : ℕ) :
    mhstLocal (T.perm ξ) (fun m ↦ (Φ m).permBiConj ξ) j q js (permAction ξ f) k =
      mhstLocal T Φ j q js f k := by
  have hlev : (T.perm ξ).levelOfScale j = T.levelOfScale j := by
    rw [HierarchicalBipartitionTree.levelOfScale_eq, HierarchicalBipartitionTree.levelOfScale_eq]
    rfl
  rw [mhstLocal, mhstLocal, hlev]
  simp only [HierarchicalBipartitionTree.perm, Finset.card_map, mhstCascade_permBiConj]
  congr 1
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp [permAction]

end InvarianceAndEquivariance

/-! ### 5. Signals on Simplicial Complexes (Sections 5–7, `main.tex:522-530`) -/

section SimplicialSignals

/-- Simplex-wise averaged signal `[f_κ]_σ = (1 / (κ + 1)) * ∑_{v ∈ σ} [f_0]_v` constructed in
Section 5 (`main.tex:523-530`) for `κ`-simplices of an abstract simplicial complex `K` from a
vertex signal `f₀ : ι → ℝ`. -/
def simplexAvgSignal {ι : Type u} (K : AbstractSimplicialComplex ι) (κ : ℕ)
    (f₀ : ι → ℝ) (σ : K.RealizationCell κ) : ℝ :=
  (∑ v ∈ σ.1.1, f₀ v) / ((κ + 1 : ℕ) : ℝ)

/-- Bounds on `simplexAvgSignal`: if `0 ≤ f₀ v ≤ 1` for every vertex `v`, then
`0 ≤ simplexAvgSignal K κ f₀ σ ≤ 1`. -/
theorem simplexAvgSignal_mem_Icc {ι : Type u} (K : AbstractSimplicialComplex ι) (κ : ℕ)
    {f₀ : ι → ℝ} (hf : ∀ v, f₀ v ∈ Set.Icc (0 : ℝ) 1) (σ : K.RealizationCell κ) :
    simplexAvgSignal K κ f₀ σ ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < (κ + 1 : ℕ) := by positivity
  rw [Set.mem_Icc, simplexAvgSignal]
  refine ⟨div_nonneg (Finset.sum_nonneg fun v _ ↦ (hf v).1) hpos.le, ?_⟩
  rw [div_le_one hpos]
  calc ∑ v ∈ σ.1.1, f₀ v ≤ ∑ _v ∈ σ.1.1, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ (hf v).2
    _ = ((κ + 1 : ℕ) : ℝ) := by simp [σ.2]

end SimplicialSignals

/-! ### 6. Joint Non-Vacuity Witness on a Four-Simplex Domain -/

section DomainWitness

/-- Region assignment for `binaryFourTree` on `Fin 4`:
level `0` is `{0, 1, 2, 3}`, level `1` is `{0, 1}` and `{2, 3}`, and level `2` is singletons. -/
def binaryFourRegion (p k : ℕ) : Finset (Fin 4) :=
  if p = 0 then Finset.univ
  else if p = 1 then if k = 0 then {0, 1} else {2, 3}
  else if k = 0 then {0} else if k = 1 then {1} else if k = 2 then {2} else {3}

/-- A 2-level binary hierarchical bipartition tree on `Fin 4`. -/
def binaryFourTree : HierarchicalBipartitionTree (Fin 4) where
  pmax := 2
  numRegions p := if p = 0 then 1 else if p = 1 then 2 else 4
  region := binaryFourRegion
  region_nonempty p _ k _ := by
    simp only [binaryFourRegion]
    split_ifs <;> decide
  numRegions_zero := rfl
  region_zero := rfl
  numRegions_pmax := rfl
  card_region_pmax k hk := by
    simp at hk
    interval_cases k <;> decide
  pairwise_disjoint p hp k₁ hk₁ k₂ hk₂ hne := by
    interval_cases p
    · simp at hk₁ hk₂; omega
    · simp at hk₁ hk₂
      interval_cases k₁ <;> interval_cases k₂ <;> first | exact absurd rfl hne | decide
    · simp at hk₁ hk₂
      interval_cases k₁ <;> interval_cases k₂ <;> first | exact absurd rfl hne | decide
  biUnion_eq_univ p hp := by
    interval_cases p <;> decide
  child_subset_parent p hp k' hk' := by
    interval_cases p
    · simp at hk'
      interval_cases k' <;> exact ⟨0, by decide, by decide⟩
    · simp at hk'
      interval_cases k'
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
  split_of_card_ge_two p hp k hk _ := by
    interval_cases p
    · have hk1 : k < 1 := by simpa using hk
      have hk0 : k = 0 := Nat.lt_one_iff.mp hk1
      subst hk0
      exact ⟨0, by decide, 1, by decide, by decide, by decide⟩
    · simp at hk
      interval_cases k
      · exact ⟨0, by decide, 1, by decide, by decide, by decide⟩
      · exact ⟨2, by decide, 3, by decide, by decide, by decide⟩

/-- Joint non-vacuity witness: on `Fin 4` (with `|α| = 4 > 1`), `binaryFourTree`, the canonical
multiscale ONB dictionary `D`, `WeightedONB.ofOrthonormalBasis`, `mhstOrder_nonexpansive`,
`mhstLocal_nonexpansive`, and `fast_decay_regionHaarVec` hold simultaneously. -/
theorem joint_mhst_domain_witness (f₁ f₂ : EuclideanSpace ℝ (Fin 4)) :
    let b0 := EuclideanSpace.basisFun (Fin 4) ℝ
    let D : MultiscaleONBDictionary (Fin 4) :=
      { maxScale := 1
        basis := fun _ ↦ b0
        basis_zero := fun i ↦ by simp [b0] }
    let Φ := fun m ↦ WeightedONB.ofOrthonormalBasis (D.basis m)
    (∀ (js : List ℕ),
        |mhstOrder Φ 1 js f₁ - mhstOrder Φ 1 js f₂| ≤ ‖f₁ - f₂‖) ∧
      (∀ (j k : ℕ), binaryFourTree.levelOfScale j ≤ binaryFourTree.pmax →
        k < binaryFourTree.numRegions (binaryFourTree.levelOfScale j) →
        ∀ (js : List ℕ),
          |mhstLocal binaryFourTree Φ j 1 js f₁ k -
              mhstLocal binaryFourTree Φ j 1 js f₂ k| ≤ ‖f₁ - f₂‖) ∧
      (∀ {β : ℝ}, 0 < β →
        |∑ σ : Fin 4, f₁ σ * regionHaarVec ({0} : Finset (Fin 4)) {1} σ| ≤
          treeHolderSeminorm binaryFourTree β f₁ *
            (({0, 1} : Finset (Fin 4)).card : ℝ) ^ (β + (1 : ℝ) / 2)) := by
  intro b0 D Φ
  refine ⟨?_, ?_, ?_⟩
  · intro js
    exact mhstOrder_nonexpansive D js f₁ f₂
  · intro j k hj hk js
    exact mhstLocal_nonexpansive binaryFourTree D hj hk js f₁ f₂
  · intro β hβ
    have hunion : ({0} : Finset (Fin 4)) ∪ {1} = binaryFourTree.region 1 0 := by decide
    have h := fast_decay_regionHaarVec binaryFourTree hβ f₁ (p := 1) (k := 0)
      (R₁ := {0}) (R₂ := {1}) (by decide) (by decide) (by decide) (by decide) (by decide)
      hunion.symm
    rw [← hunion] at h
    exact h

end DomainWitness

end Papers.arxiv_2311_10270
