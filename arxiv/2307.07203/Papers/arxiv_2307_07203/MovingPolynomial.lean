module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: R. Cavoretto, F. Dell'Accio, A. De Rossi,
F. Di Tommaso, N. Siar, A. Sommariva, and M. Vianello, "Numerical cubature on scattered data by
adaptive interpolation", arXiv:2307.07203 (v1), https://arxiv.org/abs/2307.07203. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2307_07203.ResampledCubature

/-!
# Adaptive Moving Bivariate Polynomial Interpolation and Discrete Leja Points

Subsection 2.1 moving polynomial interpolation and greedy discrete Leja extraction theory of
Cavoretto et al. (`arXiv:2307.07203v1`), building on `Papers.arxiv_2307_07203.ResampledCubature`
and `PaperLib.NumericalAnalysis.Approximation.Shepard.MeshPacking`.

## Main declarations

* `Papers.arxiv_2307_07203.bivariatePolyDim_eq`,
  `Papers.arxiv_2307_07203.bivariatePolyDim_pos`,
  `Papers.arxiv_2307_07203.bivariatePolyDim_mono`, `Papers.arxiv_2307_07203.biIndexToFin2`,
  `Papers.arxiv_2307_07203.bivariateMonomial`,
  `Papers.arxiv_2307_07203.memCd1_two_iff_biIndex`,
  `Papers.arxiv_2307_07203.cd1Seminorm_two_eq_biIndex_sSup`.
* `Papers.arxiv_2307_07203.lexBiIndexEquiv`,
  `Papers.arxiv_2307_07203.bivariateScaledVandermonde`,
  `Papers.arxiv_2307_07203.isUnit_bivariateScaledVandermonde_iff`,
  `Papers.arxiv_2307_07203.injective_of_isPolyUnisolventOn_bivariate`,
  `Papers.arxiv_2307_07203.isStencilUnisolvent_image_of_isPolyUnisolventOn`,
  `Papers.arxiv_2307_07203.bivariatePolyInterp`, `Papers.arxiv_2307_07203.lagrangeBasisAt`,
  `Papers.arxiv_2307_07203.centerLebesgueFactor`,
  `Papers.arxiv_2307_07203.bivariateScaledVandermonde_inv_zero_eq_lagrangeBasisAt`,
  `Papers.arxiv_2307_07203.centerLebesgueFactor_eq_sum_abs_lagrangeBasisAt`,
  `Papers.arxiv_2307_07203.centerLebesgueFactor_eq_of_pos`,
  `Papers.arxiv_2307_07203.centerLebesgueFactor_perm_cols_eq`,
  `Papers.arxiv_2307_07203.one_le_centerLebesgueFactor`,
  `Papers.arxiv_2307_07203.bivariateScaledVandermonde_inv_zero_eq_adjugate_div_det`.
* `Papers.arxiv_2307_07203.abs_sub_bivariatePolyInterp_le_sharp`,
  `Papers.arxiv_2307_07203.abs_sub_bivariatePolyInterp_le`.
* `Papers.arxiv_2307_07203.isPolyUnisolventOn_iff_injective_polyEvalMatrix`,
  `Papers.arxiv_2307_07203.isPolyUnisolventOn_iff_rank_polyEvalMatrix`,
  `Papers.arxiv_2307_07203.grlexBiIndexEquiv`, `Papers.arxiv_2307_07203.grlexBiIndexAt`,
  `Papers.arxiv_2307_07203.discreteLejaStepMatrix`,
  `Papers.arxiv_2307_07203.discreteLejaIndices`, `Papers.arxiv_2307_07203.discreteLejaPoints`,
  `Papers.arxiv_2307_07203.discreteLejaPoints_eq_of_pos`,
  `Papers.arxiv_2307_07203.isPolyUnisolventOn_discreteLejaPoints`,
  `Papers.arxiv_2307_07203.isPolyUnisolventOn_discreteLejaPoints_prefix`,
  `Papers.arxiv_2307_07203.abs_sub_bivariatePolyInterp_discreteLejaPoints_le`,
  `Papers.arxiv_2307_07203.movingPolyInterp_unitSquare_witness`.

## Source correspondence

`main.tex` (arXiv:2307.07203v1):
* Subsection 2.1: `bivariatePolyDim_eq`,
  `biIndexToFin2`, `bivariateMonomial`, `memCd1_two_iff_biIndex`, `cd1Seminorm_two_eq_biIndex_sSup`.
* Subsection 2.1: `lexBiIndexEquiv`,
  `bivariateScaledVandermonde`, `isUnit_bivariateScaledVandermonde_iff`, `bivariatePolyInterp`,
  `lagrangeBasisAt`, `centerLebesgueFactor`,
  `bivariateScaledVandermonde_inv_zero_eq_lagrangeBasisAt`,
  `centerLebesgueFactor_eq_sum_abs_lagrangeBasisAt`,
  `bivariateScaledVandermonde_inv_zero_eq_adjugate_div_det`,
  `abs_sub_bivariatePolyInterp_le_sharp`, `abs_sub_bivariatePolyInterp_le`.
* Subsection 2.1, discrete Leja point extraction (`[BDMSV10]`):
  `isPolyUnisolventOn_iff_injective_polyEvalMatrix`, `isPolyUnisolventOn_iff_rank_polyEvalMatrix`,
  `grlexBiIndexEquiv`, `discreteLejaIndices`, `discreteLejaPoints`,
  `isPolyUnisolventOn_discreteLejaPoints`, `isPolyUnisolventOn_discreteLejaPoints_prefix`,
  `abs_sub_bivariatePolyInterp_discreteLejaPoints_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_07203

open Set Function Matrix RadialBasis Shepard
open scoped BigOperators ContDiff Matrix

local notation:max "Euc2" => EuclideanSpace ℝ (Fin 2)
local notation:max "Poly2 " d:arg => RadialBasis.euclideanPolySubspace 2 d
local notation:max "Mon2 " v:arg => RadialBasis.euclideanMonomial 2 v
local notation:max "mDim " d:arg => (d + 1) * (d + 2) / 2

/-! ### 1. Bivariate Polynomial Dimension and Bi-Index $C^{d,1}(K)$ Bridge -/

section BiIndexDefs
private lemma choose_two_add_eq (d : ℕ) : (2 + d).choose d = mDim d := by
  rw [Nat.add_comm 2 d, Nat.choose_symm_add, Nat.choose_two_right]; simp [Nat.mul_comm]
/-- Dimension formula $m_d = \dim_{\mathbb{R}} \mathbb{P}_d(\mathbb{R}^2) = (d + 1)(d + 2) / 2$. -/
theorem bivariatePolyDim_eq (d : ℕ) : Module.finrank ℝ (Poly2 d) = mDim d := by
  rw [finrank_euclideanPolySubspace, choose_two_add_eq]
/-- Positivity of the bivariate polynomial space dimension $m_d = (d + 1)(d + 2) / 2 \ge 1$. -/
theorem bivariatePolyDim_pos (d : ℕ) : 0 < mDim d := by
  rw [← choose_two_add_eq]; exact Nat.choose_pos (Nat.le_add_left d 2)
/-- Monotonicity of $m_d = (d + 1)(d + 2) / 2$ in the degree $d$. -/
theorem bivariatePolyDim_mono {k d : ℕ} (hk : k ≤ d) : mDim k ≤ mDim d := by
  rw [← choose_two_add_eq, ← choose_two_add_eq, Nat.add_comm 2 k, Nat.choose_symm_add,
    Nat.add_comm 2 d, Nat.choose_symm_add]
  exact Nat.choose_le_choose 2 (Nat.add_le_add_right hk 2)
private lemma lt_bivariatePolyDim_self (r : ℕ) : r < mDim r := by
  have hdiv : r + 1 ≤ mDim r :=
    (Nat.le_div_iff_mul_le zero_lt_two).mpr (Nat.mul_le_mul_left (r + 1) (by omega))
  omega
/-- Conversion of a planar bi-index $\alpha = (\alpha_1, \alpha_2) \in \mathbb{N}^2$ into a
two-variable multi-index `Fin 2 → ℕ`. -/
@[expose] def biIndexToFin2 (α : ℕ × ℕ) : Fin 2 → ℕ := ![α.1, α.2]
theorem biIndexToFin2_def (α : ℕ × ℕ) : biIndexToFin2 α = ![α.1, α.2] := rfl
@[simp, grind =] theorem biIndexToFin2_zero (α : ℕ × ℕ) : biIndexToFin2 α 0 = α.1 := rfl
@[simp, grind =] theorem biIndexToFin2_one (α : ℕ × ℕ) : biIndexToFin2 α 1 = α.2 := rfl
@[simp, grind =] theorem biIndexToFin2_zero_pair : biIndexToFin2 (0, 0) = 0 := by
  ext i; fin_cases i <;> rfl
/-- Total degree $\sum_j \alpha_j = \alpha_1 + \alpha_2$ of a planar bi-index. -/
@[grind =] theorem sum_biIndexToFin2 (α : ℕ × ℕ) :
    (∑ j : Fin 2, biIndexToFin2 α j) = α.1 + α.2 := Fin.sum_univ_two _
private lemma biIndexToFin2_eta (v : Fin 2 → ℕ) : biIndexToFin2 (v 0, v 1) = v := by
  ext i; fin_cases i <;> rfl
/-- Componentwise bivariate monomial $P^\alpha = x^{\alpha_1} y^{\alpha_2}$ on `Euc2`. -/
@[expose] def bivariateMonomial (α : ℕ × ℕ) (P : Euc2) : ℝ := (P 0) ^ α.1 * (P 1) ^ α.2
theorem bivariateMonomial_def (α : ℕ × ℕ) (P : Euc2) :
    bivariateMonomial α P = (P 0) ^ α.1 * (P 1) ^ α.2 := rfl
/-- The $(0, 0)$ bivariate monomial evaluates identically to $1$. -/
@[grind =] theorem bivariateMonomial_zero (P : Euc2) : bivariateMonomial (0, 0) P = 1 := by
  simp [bivariateMonomial_def]
/-- Bridge between `Shepard.bivariateMonomial` and `RadialBasis.euclideanMonomial 2`. -/
theorem bivariateMonomial_eq_euclideanMonomial (α : ℕ × ℕ) :
    bivariateMonomial α = Mon2 (biIndexToFin2 α) := by
  ext P; simp [bivariateMonomial_def, euclideanMonomial_def, Fin.prod_univ_two]
@[simp, grind =] theorem bivariateMonomial_apply_eq_euclideanMonomial (α : ℕ × ℕ) (P : Euc2) :
    bivariateMonomial α P = Mon2 (biIndexToFin2 α) P :=
  congrFun (bivariateMonomial_eq_euclideanMonomial α) P
/-- Every bivariate monomial with $\alpha_1 + \alpha_2 \le d$ belongs to
`RadialBasis.euclideanPolySubspace 2 d`. -/
theorem bivariateMonomial_mem_euclideanPolySubspace {d : ℕ} {α : ℕ × ℕ} (hα : α.1 + α.2 ≤ d) :
    bivariateMonomial α ∈ Poly2 d := by
  rw [bivariateMonomial_eq_euclideanMonomial]
  exact euclideanMonomial_mem_euclideanPolySubspace (by simpa using hα)
/-- Scaling homogeneity $({\lambda P})^\alpha = \lambda^{\alpha_1 + \alpha_2} P^\alpha$ of
`Shepard.bivariateMonomial`. -/
theorem bivariateMonomial_smul (α : ℕ × ℕ) (c : ℝ) (P : Euc2) :
    bivariateMonomial α (c • P) = c ^ (α.1 + α.2) * bivariateMonomial α P := by
  simp only [bivariateMonomial_def, PiLp.smul_apply, smul_eq_mul, mul_pow, pow_add]; ring
private lemma sum_mul_bivariateMonomial_mem {d : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (α : ι → ℕ × ℕ) (hα : ∀ i, (α i).1 + (α i).2 ≤ d) :
    (fun u : Euc2 ↦ ∑ i : ι, c i * bivariateMonomial (α i) u) ∈ Poly2 d := by
  rw [show (fun u : Euc2 ↦ ∑ i : ι, c i * bivariateMonomial (α i) u) =
      ∑ i : ι, c i • bivariateMonomial (α i) by ext u; simp [Finset.sum_apply]]
  exact (Poly2 d).sum_mem fun i _ ↦
    (Poly2 d).smul_mem _ (bivariateMonomial_mem_euclideanPolySubspace (hα i))
private lemma comp_smul_add_mem_poly2 {d : ℕ} {q : Euc2 → ℝ} (hq : q ∈ Poly2 d)
    (c : ℝ) (a : Euc2) : (fun x : Euc2 ↦ q (c • x + a)) ∈ Poly2 d :=
  comp_linearMap_add_mem_euclideanPolySubspace hq (c • LinearMap.id) a
private lemma comp_smul_sub_mem_poly2 {d : ℕ} {q : Euc2 → ℝ} (hq : q ∈ Poly2 d)
    (c : ℝ) (a : Euc2) : (fun x : Euc2 ↦ q (c • (x - a))) ∈ Poly2 d := by
  rw [show (fun x : Euc2 ↦ q (c • (x - a))) = fun x ↦ q (c • x + -(c • a)) by
    ext x; rw [smul_sub, sub_eq_add_neg]]
  exact comp_smul_add_mem_poly2 hq c (-(c • a))
/-- Bi-index characterization of membership in $C^{d,1}(K)$ on planar domains $K \subseteq
\mathbb{R}^2$. -/
theorem memCd1_two_iff_biIndex {d : ℕ} {K : Set Euc2} {f : Euc2 → ℝ} :
    MemCd1 2 d K f ↔ ContDiffOn ℝ d f K ∧
      ∃ L ≥ 0, ∀ α : ℕ × ℕ, α.1 + α.2 = d → ∀ P ∈ K, ∀ Q ∈ K,
        |multiPartialWithin (biIndexToFin2 α) K f P -
          multiPartialWithin (biIndexToFin2 α) K f Q| ≤ L * ‖P - Q‖ := by
  rw [memCd1_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨L, hL0, hL⟩ ↦ ⟨L, hL0, fun α hα ↦ hL (biIndexToFin2 α)
    (by simpa using hα)⟩, fun ⟨L, hL0, hL⟩ ↦ ⟨L, hL0, fun v hv ↦ ?_⟩⟩
  rw [← biIndexToFin2_eta v]; exact hL (v 0, v 1) (by simpa [Fin.sum_univ_two] using hv)
/-- **Bi-index $C^{d,1}(K)$ seminorm identity**: `Shepard.cd1Seminorm 2 d K f` coincides with the
supremum of difference quotients of bi-index partial derivatives $D^\alpha f$ with
$\alpha_1 + \alpha_2 = d$. -/
theorem cd1Seminorm_two_eq_biIndex_sSup (d : ℕ) (K : Set Euc2) (f : Euc2 → ℝ) :
    cd1Seminorm 2 d K f =
      sSup {q : ℝ | ∃ (α : ℕ × ℕ) (P Q : Euc2), α.1 + α.2 = d ∧ P ∈ K ∧ Q ∈ K ∧ P ≠ Q ∧
        q = |multiPartialWithin (biIndexToFin2 α) K f P -
          multiPartialWithin (biIndexToFin2 α) K f Q| / ‖P - Q‖} := by
  rw [cd1Seminorm_def]; congr 1; ext q; simp only [Set.mem_ofPred]; constructor
  · rintro ⟨v, P, Q, hv, hP, hQ, hPQ, rfl⟩
    exact ⟨(v 0, v 1), P, Q, by simpa [Fin.sum_univ_two] using hv, hP, hQ, hPQ,
      by rw [biIndexToFin2_eta]⟩
  · rintro ⟨α, P, Q, hα, hP, hQ, hPQ, rfl⟩
    exact ⟨biIndexToFin2 α, P, Q, by simpa using hα, hP, hQ, hPQ, rfl⟩
end BiIndexDefs

/-! ### 2. Bi-Index Orderings, Scaled Vandermonde Matrix, and Center Lebesgue Factor -/

section OrderedBiIndex
private def biIndexFinset (d : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (d + 1)) ×ˢ (Finset.range (d + 1))).filter fun α ↦ α.1 + α.2 ≤ d
private lemma mem_biIndexFinset {d : ℕ} {α : ℕ × ℕ} : α ∈ biIndexFinset d ↔ α.1 + α.2 ≤ d := by
  simp only [biIndexFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
private def biIndexLatticeEquiv (d : ℕ) :
    {α : ℕ × ℕ // α.1 + α.2 ≤ d} ≃ MvPolynomial.PrincipalLattice 2 d where
  toFun α := ⟨biIndexToFin2 α.1, by simpa using α.2⟩
  invFun v := ⟨(v.1 0, v.1 1), by simpa [Fin.sum_univ_two] using v.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (biIndexToFin2_eta v)
private lemma card_biIndexFinset (d : ℕ) : (biIndexFinset d).card = mDim d := by
  let e : ↥(biIndexFinset d) ≃ {α : ℕ × ℕ // α.1 + α.2 ≤ d} :=
    { toFun := fun α ↦ ⟨α.1, mem_biIndexFinset.mp α.2⟩
      invFun := fun α ↦ ⟨α.1, mem_biIndexFinset.mpr α.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  calc (biIndexFinset d).card = Fintype.card ↥(biIndexFinset d) := (Fintype.card_coe _).symm
    _ = Fintype.card (MvPolynomial.PrincipalLattice 2 d) :=
        Fintype.card_congr (e.trans (biIndexLatticeEquiv d))
    _ = (2 + d).choose d := MvPolynomial.card_principalLattice 2 d
    _ = mDim d := choose_two_add_eq d
private def orderBiIndexSubtypeEquiv {β : Type*} (emb : (ℕ × ℕ) ↪ β) (unemb : β → ℕ × ℕ)
    (hleft : ∀ α, unemb (emb α) = α) (d : ℕ) :
    ↥((biIndexFinset d).map emb) ≃ {α : ℕ × ℕ // α.1 + α.2 ≤ d} where
  toFun u := ⟨unemb u.1, by
    obtain ⟨α, hα, hEq⟩ := Finset.mem_map.mp u.2; rw [← hEq, hleft]; exact mem_biIndexFinset.mp hα⟩
  invFun α := ⟨emb α.1, Finset.mem_map.mpr ⟨α.1, mem_biIndexFinset.mpr α.2, rfl⟩⟩
  left_inv u := by
    obtain ⟨α, -, hEq⟩ := Finset.mem_map.mp u.2
    apply Subtype.ext; change emb (unemb u.1) = u.1; rw [← hEq, hleft]
  right_inv α := Subtype.ext (hleft α.1)
private def orderBiIndexEquiv {β : Type*} [LinearOrder β] (emb : (ℕ × ℕ) ↪ β) (unemb : β → ℕ × ℕ)
    (hleft : ∀ α, unemb (emb α) = α) (d : ℕ) : Fin (mDim d) ≃ {α : ℕ × ℕ // α.1 + α.2 ≤ d} :=
  (((biIndexFinset d).map emb).orderIsoOfFin
    (by rw [Finset.card_map, card_biIndexFinset])).toEquiv.trans
    (orderBiIndexSubtypeEquiv emb unemb hleft d)
private lemma emb_orderBiIndexEquiv {β : Type*} [LinearOrder β] (emb : (ℕ × ℕ) ↪ β)
    (unemb : β → ℕ × ℕ) (hleft : ∀ α, unemb (emb α) = α) (d : ℕ) (i : Fin (mDim d)) :
    emb (orderBiIndexEquiv emb unemb hleft d i).1 =
      (((biIndexFinset d).map emb).orderIsoOfFin
        (by rw [Finset.card_map, card_biIndexFinset]) i).1 :=
  congrArg Subtype.val ((orderBiIndexSubtypeEquiv emb unemb hleft d).symm_apply_apply _)
private lemma orderBiIndexEquiv_lt_iff {β : Type*} [LinearOrder β] (emb : (ℕ × ℕ) ↪ β)
    (unemb : β → ℕ × ℕ) (hleft : ∀ α, unemb (emb α) = α) (d : ℕ) (i j : Fin (mDim d)) :
    i < j ↔ emb (orderBiIndexEquiv emb unemb hleft d i).1 <
      emb (orderBiIndexEquiv emb unemb hleft d j).1 := by
  let iso := ((biIndexFinset d).map emb).orderIsoOfFin (by rw [Finset.card_map, card_biIndexFinset])
  rw [show (i < j) ↔ (iso i).1 < (iso j).1 from iso.lt_iff_lt.symm,
    emb_orderBiIndexEquiv, emb_orderBiIndexEquiv]
private lemma orderBiIndexEquiv_le_iff {β : Type*} [LinearOrder β] (emb : (ℕ × ℕ) ↪ β)
    (unemb : β → ℕ × ℕ) (hleft : ∀ α, unemb (emb α) = α) (d : ℕ) (i j : Fin (mDim d)) :
    i ≤ j ↔ emb (orderBiIndexEquiv emb unemb hleft d i).1 ≤
      emb (orderBiIndexEquiv emb unemb hleft d j).1 := by
  let iso := ((biIndexFinset d).map emb).orderIsoOfFin (by rw [Finset.card_map, card_biIndexFinset])
  rw [show (i ≤ j) ↔ (iso i).1 ≤ (iso j).1 from iso.le_iff_le.symm,
    emb_orderBiIndexEquiv, emb_orderBiIndexEquiv]

/-- Lexicographically ordered bijection between `Fin ((d + 1) * (d + 2) / 2)` and the planar
bi-indices `{α : ℕ × ℕ // α.1 + α.2 ≤ d}`. -/
def lexBiIndexEquiv (d : ℕ) : Fin (mDim d) ≃ {α : ℕ × ℕ // α.1 + α.2 ≤ d} :=
  orderBiIndexEquiv ⟨toLex, toLex.injective⟩ ofLex (fun _ ↦ rfl) d
/-- Strict lexicographic monotonicity of `Shepard.lexBiIndexEquiv`. -/
theorem lexBiIndexEquiv_lt_iff (d : ℕ) (i j : Fin (mDim d)) :
    i < j ↔ Prod.Lex (· < ·) (· < ·) (lexBiIndexEquiv d i).1 (lexBiIndexEquiv d j).1 :=
  orderBiIndexEquiv_lt_iff ⟨toLex, toLex.injective⟩ ofLex (fun _ ↦ rfl) d i j
/-- Non-strict lexicographic monotonicity of `Shepard.lexBiIndexEquiv`. -/
theorem lexBiIndexEquiv_le_iff (d : ℕ) (i j : Fin (mDim d)) :
    i ≤ j ↔ Prod.Lex (· < ·) (· ≤ ·) (lexBiIndexEquiv d i).1 (lexBiIndexEquiv d j).1 :=
  orderBiIndexEquiv_le_iff ⟨toLex, toLex.injective⟩ ofLex (fun _ ↦ rfl) d i j
/-- The first bi-index in `Shepard.lexBiIndexEquiv d` is `(0, 0)` (the constant monomial $1$). -/
@[simp, grind =] theorem lexBiIndexEquiv_zero (d : ℕ) (h0 : 0 < mDim d) :
    (lexBiIndexEquiv d ⟨0, h0⟩).1 = (0, 0) := by
  let k := (lexBiIndexEquiv d).symm ⟨(0, 0), Nat.zero_le d⟩
  have hk_eq : (lexBiIndexEquiv d k).1 = (0, 0) :=
    congrArg Subtype.val ((lexBiIndexEquiv d).apply_symm_apply _)
  have hle := (lexBiIndexEquiv_le_iff d ⟨0, h0⟩ k).mp (Fin.mk_le_mk.mpr (Nat.zero_le k.1))
  rw [hk_eq] at hle; generalize hp : (lexBiIndexEquiv d ⟨0, h0⟩).1 = p at hle ⊢
  rcases p with ⟨a, b⟩; cases hle with
  | left _ _ hlt => exact (Nat.not_lt_zero _ hlt).elim
  | right _ hle2 => exact Prod.ext rfl (Nat.eq_zero_of_le_zero hle2)
end OrderedBiIndex

section ScaledVandermonde
/-- Scaled bivariate Vandermonde matrix $V_{h,d} = [((\xi_i - \overline{P}) / h)^\alpha]$ in the
lexicographically ordered monomial basis centered at $\overline{P}$ with radius $h$. -/
@[expose] noncomputable def bivariateScaledVandermonde (d : ℕ) (Pbar : Euc2) (h : ℝ)
    (ξ : Fin (mDim d) → Euc2) : Matrix (Fin (mDim d)) (Fin (mDim d)) ℝ :=
  Matrix.of fun i k ↦ bivariateMonomial (lexBiIndexEquiv d k).1 (h⁻¹ • (ξ i - Pbar))
theorem bivariateScaledVandermonde_def (d : ℕ) (Pbar : Euc2) (h : ℝ) (ξ : Fin (mDim d) → Euc2) :
    bivariateScaledVandermonde d Pbar h ξ =
      Matrix.of fun i k ↦ bivariateMonomial (lexBiIndexEquiv d k).1 (h⁻¹ • (ξ i - Pbar)) := rfl
@[simp, grind =] theorem bivariateScaledVandermonde_apply (d : ℕ) (Pbar : Euc2) (h : ℝ)
    (ξ : Fin (mDim d) → Euc2) (i k : Fin (mDim d)) :
    bivariateScaledVandermonde d Pbar h ξ i k =
      bivariateMonomial (lexBiIndexEquiv d k).1 (h⁻¹ • (ξ i - Pbar)) := rfl
/-- The first column of `bivariateScaledVandermonde` (corresponding to $\alpha = (0, 0)$) is
identically $1$. -/
@[grind =] theorem bivariateScaledVandermonde_zero_col (d : ℕ) (Pbar : Euc2) (h : ℝ)
    (ξ : Fin (mDim d) → Euc2) (i : Fin (mDim d)) (h0 : 0 < mDim d) :
    bivariateScaledVandermonde d Pbar h ξ i ⟨0, h0⟩ = 1 := by
  simp [bivariateScaledVandermonde_apply]

private def lexLatticeEquiv (d : ℕ) : Fin (mDim d) ≃ MvPolynomial.PrincipalLattice 2 d :=
  (lexBiIndexEquiv d).trans (biIndexLatticeEquiv d)
private lemma bivariateMonomial_lex_eq_polyBasis (d : ℕ) (k : Fin (mDim d)) :
    bivariateMonomial (lexBiIndexEquiv d k).1 =
      (euclideanPolyBasis 2 d (lexLatticeEquiv d k) : Euc2 → ℝ) := by
  rw [coe_euclideanPolyBasis, lexLatticeEquiv]
  exact bivariateMonomial_eq_euclideanMonomial (lexBiIndexEquiv d k).1
private lemma sum_repr_poly2 {d : ℕ} {q : Euc2 → ℝ} (hq : q ∈ Poly2 d) (u : Euc2) :
    ∑ α : MvPolynomial.PrincipalLattice 2 d,
      (euclideanPolyBasis 2 d).repr ⟨q, hq⟩ α * Mon2 α.1 u = q u := by
  have h := congrArg (Submodule.subtype (Poly2 d)) ((euclideanPolyBasis 2 d).sum_repr ⟨q, hq⟩)
  simp only [Submodule.subtype_apply, map_sum, map_smul, coe_euclideanPolyBasis] at h
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun h u
private lemma sum_repr_lexLatticeEquiv {d : ℕ} {q : Euc2 → ℝ} (hq : q ∈ Poly2 d) (u : Euc2) :
    ∑ k : Fin (mDim d), (euclideanPolyBasis 2 d).repr ⟨q, hq⟩ (lexLatticeEquiv d k) *
      bivariateMonomial (lexBiIndexEquiv d k).1 u = q u := by
  rw [← sum_repr_poly2 hq u, ← (lexLatticeEquiv d).sum_comp]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [bivariateMonomial_lex_eq_polyBasis, coe_euclideanPolyBasis]

/-- **Invertibility of the scaled bivariate Vandermonde matrix**: for $h > 0$,
`bivariateScaledVandermonde d Pbar h ξ` is a unit if and only if $\xi$ is unisolvent on
$\mathbb{P}_d(\mathbb{R}^2)$. -/
theorem isUnit_bivariateScaledVandermonde_iff {d : ℕ} {Pbar : Euc2} {h : ℝ} (hh : 0 < h)
    {ξ : Fin (mDim d) → Euc2} :
    IsUnit (bivariateScaledVandermonde d Pbar h ξ) ↔ IsPolyUnisolventOn 2 d ξ := by
  rw [← Matrix.mulVec_injective_iff_isUnit, isPolyUnisolventOn_iff]; constructor
  · intro hinj p hp hvan
    let q : Euc2 → ℝ := fun u ↦ p (h • u + Pbar)
    have hq : q ∈ Poly2 d := comp_smul_add_mem_poly2 hp h Pbar
    let c : Fin (mDim d) → ℝ := fun k ↦ (euclideanPolyBasis 2 d).repr ⟨q, hq⟩ (lexLatticeEquiv d k)
    have hVc : bivariateScaledVandermonde d Pbar h ξ *ᵥ c = 0 := by
      ext i; simp only [mulVec, dotProduct, bivariateScaledVandermonde_apply, Pi.zero_apply]
      rw [(Finset.sum_congr rfl fun k _ ↦ mul_comm _ _).trans
        (sum_repr_lexLatticeEquiv hq (h⁻¹ • (ξ i - Pbar)))]
      change p (h • (h⁻¹ • (ξ i - Pbar)) + Pbar) = 0
      rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul, sub_add_cancel]; exact hvan i
    have hc0 : c = 0 := hinj (hVc.trans (Matrix.mulVec_zero _).symm)
    ext x; have hx := sum_repr_lexLatticeEquiv hq (h⁻¹ • (x - Pbar))
    change _ = p (h • (h⁻¹ • (x - Pbar)) + Pbar) at hx
    rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul, sub_add_cancel] at hx; rw [← hx]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [show c k = 0 from congrFun hc0 k, c]
  · intro huni c₁ c₂ hc
    let c := c₁ - c₂
    have hVc : bivariateScaledVandermonde d Pbar h ξ *ᵥ c = 0 := by
      rw [Matrix.mulVec_sub, hc, sub_self]
    let q : Euc2 → ℝ := fun u ↦ ∑ k, c k * bivariateMonomial (lexBiIndexEquiv d k).1 u
    have hq_mem := sum_mul_bivariateMonomial_mem c (fun k ↦ (lexBiIndexEquiv d k).1)
      fun k ↦ (lexBiIndexEquiv d k).2
    let p : Euc2 → ℝ := fun x ↦ q (h⁻¹ • (x - Pbar))
    have hp0 : p = 0 := huni p (comp_smul_sub_mem_poly2 hq_mem h⁻¹ Pbar) fun i ↦ by
      have hi := congrFun hVc i
      simp only [mulVec, dotProduct, bivariateScaledVandermonde_apply, Pi.zero_apply] at hi
      exact (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _).trans hi
    have hlin : ∑ α : MvPolynomial.PrincipalLattice 2 d,
        c ((lexLatticeEquiv d).symm α) • Mon2 α.1 = 0 := by
      ext u; have hu := congrFun hp0 (h • u + Pbar)
      simp only [p, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hh.ne', one_smul,
        Pi.zero_apply] at hu
      rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← (lexLatticeEquiv d).sum_comp]
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hu
      rw [Equiv.symm_apply_apply, bivariateMonomial_lex_eq_polyBasis, coe_euclideanPolyBasis]
    have hall := Fintype.linearIndependent_iff.mp (linearIndependent_euclideanMonomial 2 d)
      (fun α ↦ c ((lexLatticeEquiv d).symm α)) hlin
    ext k; have hk := hall (lexLatticeEquiv d k); rw [Equiv.symm_apply_apply] at hk
    exact sub_eq_zero.mp hk

/-- Any degree-$d$ unisolvent tuple $\xi$ of length $m_d = (d + 1)(d + 2) / 2$ in $\mathbb{R}^2$ is
injective. -/
theorem injective_of_isPolyUnisolventOn_bivariate {d : ℕ} {ξ : Fin (mDim d) → Euc2}
    (huni : IsPolyUnisolventOn 2 d ξ) : Function.Injective ξ := by
  let τ : Finset Euc2 := Finset.univ.image ξ
  have huni_τ : IsPolyUnisolventOn 2 d (fun y : τ ↦ y.1) := fun p hp hvan ↦
    huni p hp fun i ↦ hvan ⟨ξ i, Finset.mem_image_of_mem ξ (Finset.mem_univ i)⟩
  have hge : mDim d ≤ τ.card := by
    have hchoose := choose_le_card_of_isPolyUnisolventOn huni_τ
    rwa [choose_two_add_eq, Fintype.card_coe] at hchoose
  have hcard : τ.card = (Finset.univ : Finset (Fin (mDim d))).card :=
    le_antisymm Finset.card_image_le (by simpa using hge)
  exact fun i j hij ↦ Finset.injOn_of_card_image_eq hcard (Finset.mem_univ i)
    (Finset.mem_univ j) hij

/-- The image finset `Finset.univ.image ξ` of a degree-$d$ unisolvent $m_d$-tuple $\xi$ satisfies
`Shepard.IsStencilUnisolvent 2 d`. -/
theorem isStencilUnisolvent_image_of_isPolyUnisolventOn {d : ℕ} {ξ : Fin (mDim d) → Euc2}
    (huni : IsPolyUnisolventOn 2 d ξ) : IsStencilUnisolvent 2 d (Finset.univ.image ξ) := by
  have hinj := injective_of_isPolyUnisolventOn_bivariate huni
  rw [isStencilUnisolvent_iff_isPolyUnisolventOn]
  refine ⟨fun p hp hvan ↦ huni p hp fun i ↦
    hvan ⟨ξ i, Finset.mem_image_of_mem ξ (Finset.mem_univ i)⟩, ?_⟩
  rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin,
    choose_two_add_eq]
end ScaledVandermonde

section BivariateInterp
variable (d : ℕ) (ξ : Fin (mDim d) → Euc2)
/-- Unique degree-$d$ bivariate polynomial interpolant $\pi_{h,d}$ of $f$ at $\xi$, bridged
directly to `Shepard.polyInterp 2 d (Finset.univ.image ξ) f`. -/
@[expose] noncomputable def bivariatePolyInterp (f : Euc2 → ℝ) : Euc2 → ℝ :=
  polyInterp 2 d (Finset.univ.image ξ) f
theorem bivariatePolyInterp_def (f : Euc2 → ℝ) :
    bivariatePolyInterp d ξ f = polyInterp 2 d (Finset.univ.image ξ) f := rfl
/-- Every `bivariatePolyInterp d ξ f` belongs to `RadialBasis.euclideanPolySubspace 2 d`. -/
theorem bivariatePolyInterp_mem (f : Euc2 → ℝ) : bivariatePolyInterp d ξ f ∈ Poly2 d :=
  polyInterp_mem 2 d (Finset.univ.image ξ) f
@[simp, grind =] theorem bivariatePolyInterp_zero : bivariatePolyInterp d ξ 0 = 0 :=
  polyInterp_zero 2 d (Finset.univ.image ξ)
@[simp, grind =] theorem bivariatePolyInterp_add (f g : Euc2 → ℝ) :
    bivariatePolyInterp d ξ (f + g) = bivariatePolyInterp d ξ f + bivariatePolyInterp d ξ g :=
  polyInterp_add 2 d (Finset.univ.image ξ) f g
@[simp, grind =] theorem bivariatePolyInterp_sub (f g : Euc2 → ℝ) :
    bivariatePolyInterp d ξ (f - g) = bivariatePolyInterp d ξ f - bivariatePolyInterp d ξ g :=
  polyInterp_sub 2 d (Finset.univ.image ξ) f g
@[simp, grind =] theorem bivariatePolyInterp_smul (c : ℝ) (f : Euc2 → ℝ) :
    bivariatePolyInterp d ξ (c • f) = c • bivariatePolyInterp d ξ f :=
  polyInterp_smul 2 d (Finset.univ.image ξ) c f
/-- Smoothness ($C^\infty$) of `Shepard.bivariatePolyInterp`. -/
theorem contDiff_bivariatePolyInterp (f : Euc2 → ℝ) : ContDiff ℝ ∞ (bivariatePolyInterp d ξ f) :=
  contDiff_polyInterp 2 d (Finset.univ.image ξ) f
/-- The $j$-th bivariate Lagrange cardinal basis polynomial $\ell_j \in \mathbb{P}_d(\mathbb{R}^2)$
associated with the node tuple $\xi$. -/
@[expose] noncomputable def lagrangeBasisAt (j : Fin (mDim d)) : Euc2 → ℝ :=
  bivariatePolyInterp d ξ (fun P ↦ if P = ξ j then 1 else 0)
theorem lagrangeBasisAt_def (j : Fin (mDim d)) :
    lagrangeBasisAt d ξ j = bivariatePolyInterp d ξ (fun P ↦ if P = ξ j then 1 else 0) := rfl
/-- Every Lagrange cardinal basis function belongs to `RadialBasis.euclideanPolySubspace 2 d`. -/
theorem lagrangeBasisAt_mem (j : Fin (mDim d)) : lagrangeBasisAt d ξ j ∈ Poly2 d :=
  bivariatePolyInterp_mem d ξ _
end BivariateInterp

section BivariateInterpProps
variable {d : ℕ} {ξ : Fin (mDim d) → Euc2}
/-- Nodal congruence of `Shepard.bivariatePolyInterp`. -/
theorem bivariatePolyInterp_congr {f g : Euc2 → ℝ} (hfg : ∀ i, f (ξ i) = g (ξ i)) :
    bivariatePolyInterp d ξ f = bivariatePolyInterp d ξ g :=
  polyInterp_congr fun _ hy ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy; exact hfg i
/-- Nodal interpolation identity $\pi_{h,d}(\xi_i) = f(\xi_i)$ on a unisolvent node tuple $\xi$. -/
theorem bivariatePolyInterp_node (huni : IsPolyUnisolventOn 2 d ξ) (f : Euc2 → ℝ)
    (i : Fin (mDim d)) : bivariatePolyInterp d ξ f (ξ i) = f (ξ i) :=
  polyInterp_apply_of_mem (isStencilUnisolvent_image_of_isPolyUnisolventOn huni) f
    (Finset.mem_image_of_mem ξ (Finset.mem_univ i))
/-- Uniqueness of the degree-$d$ bivariate interpolating polynomial on a unisolvent tuple $\xi$. -/
theorem eq_bivariatePolyInterp_of_mem (huni : IsPolyUnisolventOn 2 d ξ) {f p : Euc2 → ℝ}
    (hp : p ∈ Poly2 d) (hnodes : ∀ i, p (ξ i) = f (ξ i)) : p = bivariatePolyInterp d ξ f :=
  sub_eq_zero.mp (huni (p - bivariatePolyInterp d ξ f)
    ((Poly2 d).sub_mem hp (bivariatePolyInterp_mem d ξ f)) fun i ↦ by
      simp [hnodes i, bivariatePolyInterp_node huni f i])
/-- Exact polynomial reproduction $\pi_{h,d} = p$ for $p \in \mathbb{P}_d(\mathbb{R}^2)$ on a
unisolvent tuple $\xi$. -/
theorem bivariatePolyInterp_eq_self_of_mem (huni : IsPolyUnisolventOn 2 d ξ) {p : Euc2 → ℝ}
    (hp : p ∈ Poly2 d) : bivariatePolyInterp d ξ p = p :=
  polyInterp_eq_self_of_mem (isStencilUnisolvent_image_of_isPolyUnisolventOn huni) hp
/-- Kronecker delta evaluation $\ell_j(\xi_i) = \delta_{i,j}$ on a unisolvent tuple $\xi$. -/
theorem lagrangeBasisAt_node (huni : IsPolyUnisolventOn 2 d ξ) (j i : Fin (mDim d)) :
    lagrangeBasisAt d ξ j (ξ i) = if i = j then 1 else 0 := by
  rw [lagrangeBasisAt_def, bivariatePolyInterp_node huni]
  simp only [(injective_of_isPolyUnisolventOn_bivariate huni).eq_iff]
/-- Self-node evaluation $\ell_j(\xi_j) = 1$ of the $j$-th bivariate Lagrange cardinal basis
polynomial on a unisolvent tuple $\xi$. -/
theorem lagrangeBasisAt_node_self (huni : IsPolyUnisolventOn 2 d ξ) (j : Fin (mDim d)) :
    lagrangeBasisAt d ξ j (ξ j) = 1 := by simp [lagrangeBasisAt_node huni]
theorem lagrangeBasisAt_node_of_ne (huni : IsPolyUnisolventOn 2 d ξ) {j i : Fin (mDim d)}
    (hne : i ≠ j) : lagrangeBasisAt d ξ j (ξ i) = 0 := by simp [lagrangeBasisAt_node huni, hne]
/-- Lagrange cardinal basis expansion $\pi_{h,d}(P) = \sum_j f(\xi_j) \ell_j(P)$ under
unisolvency. -/
theorem bivariatePolyInterp_eq_sum_lagrangeBasisAt (huni : IsPolyUnisolventOn 2 d ξ)
    (f : Euc2 → ℝ) (P : Euc2) :
    bivariatePolyInterp d ξ f P = ∑ j, f (ξ j) * lagrangeBasisAt d ξ j P := by
  have hmem : (fun Q ↦ ∑ j, f (ξ j) * lagrangeBasisAt d ξ j Q) ∈ Poly2 d := by
    rw [show (fun Q ↦ ∑ j, f (ξ j) * lagrangeBasisAt d ξ j Q) =
        ∑ j, f (ξ j) • lagrangeBasisAt d ξ j by ext Q; simp [Finset.sum_apply]]
    exact (Poly2 d).sum_mem fun j _ ↦ (Poly2 d).smul_mem _ (lagrangeBasisAt_mem d ξ j)
  exact (congrFun (eq_bivariatePolyInterp_of_mem huni hmem fun i ↦ by
    simp [lagrangeBasisAt_node huni]) P).symm
/-- Partition of unity $\sum_j \ell_j(P) = 1$ of the bivariate Lagrange cardinal basis. -/
theorem sum_lagrangeBasisAt_eq_one (huni : IsPolyUnisolventOn 2 d ξ) (P : Euc2) :
    ∑ j, lagrangeBasisAt d ξ j P = 1 := by
  have h1 := bivariatePolyInterp_eq_sum_lagrangeBasisAt huni (fun _ ↦ 1) P
  rw [bivariatePolyInterp_eq_self_of_mem huni (const_mem_euclideanPolySubspace 2 d 1)] at h1
  simpa using h1.symm
end BivariateInterpProps

section LebesgueFactor
/-- Center Lebesgue factor $\lambda_{h,d}(\overline{P}) = \|\rho_1(V_{h,d}^{-1})\|_1$, defined as
the $\ell^1$-norm of the first row of the inverse scaled Vandermonde matrix. -/
@[expose] noncomputable def centerLebesgueFactor (d : ℕ) (Pbar : Euc2) (h : ℝ)
    (ξ : Fin (mDim d) → Euc2) : ℝ :=
  ∑ j : Fin (mDim d), |(bivariateScaledVandermonde d Pbar h ξ)⁻¹ ⟨0, bivariatePolyDim_pos d⟩ j|
theorem centerLebesgueFactor_def (d : ℕ) (Pbar : Euc2) (h : ℝ) (ξ : Fin (mDim d) → Euc2) :
    centerLebesgueFactor d Pbar h ξ =
      ∑ j : Fin (mDim d),
        |(bivariateScaledVandermonde d Pbar h ξ)⁻¹ ⟨0, bivariatePolyDim_pos d⟩ j| := rfl
/-- Nonnegativity of `Shepard.centerLebesgueFactor`. -/
theorem centerLebesgueFactor_nonneg (d : ℕ) (Pbar : Euc2) (h : ℝ) (ξ : Fin (mDim d) → Euc2) :
    0 ≤ centerLebesgueFactor d Pbar h ξ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
private lemma bivariateMonomial_lex_zero_point (d : ℕ) (k : Fin (mDim d)) (h0 : 0 < mDim d) :
    bivariateMonomial (lexBiIndexEquiv d k).1 0 = if k = ⟨0, h0⟩ then 1 else 0 := by
  by_cases hk : k = ⟨0, h0⟩
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hne : (lexBiIndexEquiv d k).1 ≠ (0, 0) := fun heq ↦
      hk ((lexBiIndexEquiv d).injective (Subtype.ext (heq.trans (lexBiIndexEquiv_zero d h0).symm)))
    generalize hp : (lexBiIndexEquiv d k).1 = p at hne ⊢; rcases p with ⟨a, b⟩
    rw [bivariateMonomial_def, PiLp.zero_apply, PiLp.zero_apply]
    rcases eq_or_ne a 0 with rfl | ha
    · rw [zero_pow (fun hb0 ↦ hne (Prod.ext rfl hb0)), mul_zero]
    · rw [zero_pow ha, zero_mul]
/-- **First Row of Inverse Scaled Vandermonde as Lagrange Cardinal Basis**: for $h > 0$ and
unisolvent $\xi$, the $(0, j)$ entry of $V_{h,d}^{-1}$ equals $\ell_j(\overline{P})$. -/
theorem bivariateScaledVandermonde_inv_zero_eq_lagrangeBasisAt {d : ℕ} (Pbar : Euc2) {h : ℝ}
    (hh : 0 < h) {ξ : Fin (mDim d) → Euc2} (huni : IsPolyUnisolventOn 2 d ξ)
    (j : Fin (mDim d)) (h0 : 0 < mDim d) :
    (bivariateScaledVandermonde d Pbar h ξ)⁻¹ ⟨0, h0⟩ j = lagrangeBasisAt d ξ j Pbar := by
  let V := bivariateScaledVandermonde d Pbar h ξ
  have hdet : IsUnit V.det :=
    (Matrix.isUnit_iff_isUnit_det V).mp ((isUnit_bivariateScaledVandermonde_iff hh).mpr huni)
  let q : Euc2 → ℝ := fun u ↦ lagrangeBasisAt d ξ j (h • u + Pbar)
  have hq : q ∈ Poly2 d := comp_smul_add_mem_poly2 (lagrangeBasisAt_mem d ξ j) h Pbar
  let c : Fin (mDim d) → ℝ := fun k ↦ (euclideanPolyBasis 2 d).repr ⟨q, hq⟩ (lexLatticeEquiv d k)
  have hc0 : c ⟨0, h0⟩ = lagrangeBasisAt d ξ j Pbar := by
    have hq0 := sum_repr_lexLatticeEquiv hq 0
    simp only [bivariateMonomial_lex_zero_point d _ h0, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hq0
    simpa [c, q] using hq0
  have hVc : V *ᵥ c = Pi.single j 1 := by
    ext i; simp only [V, mulVec, dotProduct, bivariateScaledVandermonde_apply, Pi.single_apply]
    rw [(Finset.sum_congr rfl fun k _ ↦ mul_comm _ _).trans
      (sum_repr_lexLatticeEquiv hq (h⁻¹ • (ξ i - Pbar)))]
    change lagrangeBasisAt d ξ j (h • (h⁻¹ • (ξ i - Pbar)) + Pbar) = _
    rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul, sub_add_cancel, lagrangeBasisAt_node huni]
  have hinv_c : V⁻¹ *ᵥ (V *ᵥ c) = c := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hdet, Matrix.one_mulVec]
  simpa [Matrix.mulVec_single, hc0] using
    (congrFun (hinv_c.symm.trans (congrArg (V⁻¹ *ᵥ ·) hVc)) ⟨0, h0⟩).symm
/-- **Lagrange Lebesgue Function Identity**: for $h > 0$ and unisolvent $\xi$,
$\lambda_{h,d}(\overline{P}) = \sum_{j} |\ell_j(\overline{P})|$. -/
theorem centerLebesgueFactor_eq_sum_abs_lagrangeBasisAt {d : ℕ} (Pbar : Euc2) {h : ℝ}
    (hh : 0 < h) {ξ : Fin (mDim d) → Euc2} (huni : IsPolyUnisolventOn 2 d ξ) :
    centerLebesgueFactor d Pbar h ξ = ∑ j, |lagrangeBasisAt d ξ j Pbar| := by
  rw [centerLebesgueFactor_def]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [bivariateScaledVandermonde_inv_zero_eq_lagrangeBasisAt Pbar hh huni j
      (bivariatePolyDim_pos d)]
/-- **Scale invariance of `Shepard.centerLebesgueFactor`**: $\lambda_{h_1, d}(\overline{P}) =
\lambda_{h_2, d}(\overline{P})$ for all positive radii $h_1, h_2 > 0$. -/
theorem centerLebesgueFactor_eq_of_pos {d : ℕ} (Pbar : Euc2) {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (ξ : Fin (mDim d) → Euc2) :
    centerLebesgueFactor d Pbar h₁ ξ = centerLebesgueFactor d Pbar h₂ ξ := by
  by_cases huni : IsPolyUnisolventOn 2 d ξ
  · rw [centerLebesgueFactor_eq_sum_abs_lagrangeBasisAt Pbar hh₁ huni,
      centerLebesgueFactor_eq_sum_abs_lagrangeBasisAt Pbar hh₂ huni]
  · have hnu₁ : ¬ IsUnit (bivariateScaledVandermonde d Pbar h₁ ξ).det := by
      rwa [← Matrix.isUnit_iff_isUnit_det, isUnit_bivariateScaledVandermonde_iff hh₁]
    have hnu₂ : ¬ IsUnit (bivariateScaledVandermonde d Pbar h₂ ξ).det := by
      rwa [← Matrix.isUnit_iff_isUnit_det, isUnit_bivariateScaledVandermonde_iff hh₂]
    rw [centerLebesgueFactor_def, centerLebesgueFactor_def,
      Matrix.nonsing_inv_apply_not_isUnit _ hnu₁, Matrix.nonsing_inv_apply_not_isUnit _ hnu₂]
private lemma isUnit_submatrix_id_perm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (σ : Equiv.Perm n) : IsUnit (A.submatrix id σ) ↔ IsUnit A := by
  have hfwd : ∀ (B : Matrix n n ℝ) (τ : Equiv.Perm n), IsUnit B → IsUnit (B.submatrix id τ) := by
    intro B τ hB
    have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
    have hmul : (B.submatrix id τ) * (B⁻¹.submatrix τ id) = 1 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      rw [Equiv.sum_comp τ fun k ↦ B i k * B⁻¹ k j, ← Matrix.mul_apply,
        Matrix.mul_nonsing_inv B hdet]
    have hd := congrArg Matrix.det hmul; rw [Matrix.det_mul, Matrix.det_one] at hd
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_exists_inv.mpr ⟨_, hd⟩)
  refine ⟨fun h ↦ ?_, hfwd A σ⟩
  have h2 := hfwd (A.submatrix id σ) σ.symm h
  rwa [show (A.submatrix id σ).submatrix id σ.symm = A by ext i j; simp] at h2
/-- **Column-permutation invariance of `Shepard.centerLebesgueFactor`**: permuting the non-constant
basis columns of $V_{h,d}$ by any permutation $\sigma$ fixing the constant-monomial column $0$
leaves the $\ell^1$-norm of the first row of $V_{h,d}^{-1}$ unchanged. -/
theorem centerLebesgueFactor_perm_cols_eq (d : ℕ) (Pbar : Euc2) (h : ℝ) (ξ : Fin (mDim d) → Euc2)
    (σ : Equiv.Perm (Fin (mDim d))) (h0 : 0 < mDim d) (hσ : σ ⟨0, h0⟩ = ⟨0, h0⟩) :
    (∑ j, |((bivariateScaledVandermonde d Pbar h ξ).submatrix id σ)⁻¹ ⟨0, h0⟩ j|) =
      centerLebesgueFactor d Pbar h ξ := by
  let V := bivariateScaledVandermonde d Pbar h ξ
  have hinv : (V.submatrix id σ)⁻¹ = V⁻¹.submatrix σ id := by
    by_cases hu : IsUnit V.det
    · refine Matrix.inv_eq_right_inv ?_
      ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      rw [Equiv.sum_comp σ fun k ↦ V i k * V⁻¹ k j, ← Matrix.mul_apply,
        Matrix.mul_nonsing_inv V hu]
    · have hu' : ¬ IsUnit (V.submatrix id σ).det := by
        rwa [← Matrix.isUnit_iff_isUnit_det, isUnit_submatrix_id_perm,
          Matrix.isUnit_iff_isUnit_det]
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hu', Matrix.nonsing_inv_apply_not_isUnit _ hu]; rfl
  rw [hinv, centerLebesgueFactor_def]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.submatrix_apply, id_eq, hσ, V]
/-- **Lower bound $\lambda_{h,d}(\overline{P}) \ge 1$** for $h > 0$ and unisolvent $\xi$. -/
theorem one_le_centerLebesgueFactor {d : ℕ} (Pbar : Euc2) {h : ℝ} (hh : 0 < h)
    {ξ : Fin (mDim d) → Euc2} (huni : IsPolyUnisolventOn 2 d ξ) :
    1 ≤ centerLebesgueFactor d Pbar h ξ := by
  rw [centerLebesgueFactor_eq_sum_abs_lagrangeBasisAt Pbar hh huni]
  calc (1 : ℝ) = |∑ j, lagrangeBasisAt d ξ j Pbar| := by
        rw [sum_lagrangeBasisAt_eq_one huni Pbar, abs_one]
    _ ≤ ∑ j, |lagrangeBasisAt d ξ j Pbar| := Finset.abs_sum_le_sum_abs _ _
/-- **Cramer / Cofactor Representation of $V_{h,d}^{-1}$**: for $h > 0$ and unisolvent $\xi$,
$\det(V_{h,d}) \ne 0$ and the $(0, j)$ entry of $V_{h,d}^{-1}$ equals the $(0, j)$ adjugate entry
(cofactor) divided by $\det(V_{h,d})$. -/
theorem bivariateScaledVandermonde_inv_zero_eq_adjugate_div_det {d : ℕ} (Pbar : Euc2) {h : ℝ}
    (hh : 0 < h) {ξ : Fin (mDim d) → Euc2} (huni : IsPolyUnisolventOn 2 d ξ)
    (j : Fin (mDim d)) (h0 : 0 < mDim d) :
    (bivariateScaledVandermonde d Pbar h ξ).det ≠ 0 ∧
      (bivariateScaledVandermonde d Pbar h ξ)⁻¹ ⟨0, h0⟩ j =
        (bivariateScaledVandermonde d Pbar h ξ).adjugate ⟨0, h0⟩ j /
          (bivariateScaledVandermonde d Pbar h ξ).det := by
  have hdet_unit : IsUnit (bivariateScaledVandermonde d Pbar h ξ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_bivariateScaledVandermonde_iff hh).mpr huni)
  refine ⟨hdet_unit.ne_zero, ?_⟩
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', inv_mul_eq_div]
end LebesgueFactor

/-! ### 3. Pointwise Error Bounds for Adaptive Moving Polynomial Interpolation -/

/-- **Sharp All-Degrees Moving Polynomial Interpolation Error Bound**: for every $d \in \mathbb{N}$
(including $d = 0$), convex body $\Omega \subset \mathbb{R}^2$, $\overline{P} \in \Omega$, radius
$h > 0$, $f \in C^{d,1}(\Omega)$, and unisolvent stencil $\xi \subset B_h(\overline{P}) \cap
\Omega$,
$|f(\overline{P}) - \pi_{h,d}(\overline{P})| \le \lambda_{h,d}(\overline{P})
\frac{(\sqrt{2})^d}{(d + 1)!} \|f\|_{C^{d,1}(B_h(\overline{P}) \cap \Omega)} h^{d+1}$. -/
theorem abs_sub_bivariatePolyInterp_le_sharp {d : ℕ} {Ω : Set Euc2} (hΩ : IsConvexBody Ω)
    {Pbar : Euc2} (hPbar : Pbar ∈ Ω) {h : ℝ} (hh : 0 < h) {f : Euc2 → ℝ} (hf : MemCd1 2 d Ω f)
    {ξ : Fin (mDim d) → Euc2} (huni : IsPolyUnisolventOn 2 d ξ)
    (hξ : ∀ i, ξ i ∈ Metric.closedBall Pbar h ∩ Ω) :
    |f Pbar - bivariatePolyInterp d ξ f Pbar| ≤
      centerLebesgueFactor d Pbar h ξ *
        (((Real.sqrt 2) ^ d / ((d + 1).factorial : ℝ)) *
          cd1Seminorm 2 d (Metric.closedBall Pbar h ∩ Ω) f) * h ^ (d + 1) := by
  let Nh : Set Euc2 := Metric.closedBall Pbar h ∩ Ω
  have hNh : IsConvexBody Nh := hΩ.inter_closedBall hPbar hh
  have hf_Nh : MemCd1 2 d Nh f := hf.mono_inter_closedBall hΩ hPbar hh
  have hPbar_Nh : Pbar ∈ Nh := ⟨Metric.mem_closedBall_self hh.le, hPbar⟩
  let T : Euc2 → ℝ := taylorPolyWithin d Nh Pbar f
  have hT_mem : T ∈ Poly2 d := taylorPolyWithin_mem_euclideanPolySubspace d Nh Pbar f
  have hsplit : f Pbar - bivariatePolyInterp d ξ f Pbar =
      ∑ j, (T (ξ j) - f (ξ j)) * lagrangeBasisAt d ξ j Pbar := by
    have hTP : T Pbar = f Pbar := taylorPolyWithin_self d Nh Pbar f
    calc f Pbar - bivariatePolyInterp d ξ f Pbar
        = bivariatePolyInterp d ξ T Pbar - bivariatePolyInterp d ξ f Pbar := by
          rw [bivariatePolyInterp_eq_self_of_mem huni hT_mem, hTP]
      _ = bivariatePolyInterp d ξ (T - f) Pbar := by rw [bivariatePolyInterp_sub]; rfl
      _ = ∑ j, (T (ξ j) - f (ξ j)) * lagrangeBasisAt d ξ j Pbar :=
          bivariatePolyInterp_eq_sum_lagrangeBasisAt huni (T - f) Pbar
  let M : ℝ := ((Real.sqrt 2) ^ d / ((d + 1).factorial : ℝ)) * cd1Seminorm 2 d Nh f
  have hM_nonneg : 0 ≤ M := by have := cd1Seminorm_nonneg 2 d Nh f; positivity
  have hnode_err : ∀ j, |T (ξ j) - f (ξ j)| ≤ M * h ^ (d + 1) := fun j ↦ by
    rw [abs_sub_comm]
    have htay := abs_sub_taylorPolyWithin_le_cd1 hNh hf_Nh hPbar_Nh (hξ j)
    have hdist : ‖ξ j - Pbar‖ ≤ h := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hξ j).1
    exact htay.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hdist (d + 1)) hM_nonneg)
  calc |f Pbar - bivariatePolyInterp d ξ f Pbar|
      = |∑ j, (T (ξ j) - f (ξ j)) * lagrangeBasisAt d ξ j Pbar| := by rw [hsplit]
    _ ≤ ∑ j, |(T (ξ j) - f (ξ j)) * lagrangeBasisAt d ξ j Pbar| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |lagrangeBasisAt d ξ j Pbar| * |T (ξ j) - f (ξ j)| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, mul_comm]
    _ ≤ ∑ j, |lagrangeBasisAt d ξ j Pbar| * (M * h ^ (d + 1)) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hnode_err j) (abs_nonneg _)
    _ = (∑ j, |lagrangeBasisAt d ξ j Pbar|) * (M * h ^ (d + 1)) := (Finset.sum_mul _ _ _).symm
    _ = centerLebesgueFactor d Pbar h ξ * M * h ^ (d + 1) := by
        rw [centerLebesgueFactor_eq_sum_abs_lagrangeBasisAt Pbar hh huni]; ring

/-- **Pointwise Error Bound for Adaptive Moving Polynomial Interpolation**:
for $d \ge 1$, convex body $\Omega \subset \mathbb{R}^2$, $\overline{P} \in \Omega$, $h > 0$,
$f \in C^{d,1}(\Omega)$, and unisolvent stencil $\xi \subset \mathcal{N}_h = B_h(\overline{P})
\cap \Omega$,
$|f(\overline{P}) - \pi_{h,d}(\overline{P})| \le \lambda_{h,d}(\overline{P}) C_{h,d} h^{d+1}$
with $C_{h,d} = \frac{2^d}{(d - 1)!} \|f\|_{C^{d,1}(\mathcal{N}_h)}$. -/
theorem abs_sub_bivariatePolyInterp_le {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsConvexBody Ω)
    {Pbar : EuclideanSpace ℝ (Fin 2)} (hPbar : Pbar ∈ Ω) {h : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : MemCd1 2 d Ω f)
    {ξ : Fin ((d + 1) * (d + 2) / 2) → EuclideanSpace ℝ (Fin 2)}
    (huni : IsPolyUnisolventOn 2 d ξ)
    (hξ : ∀ i, ξ i ∈ Metric.closedBall Pbar h ∩ Ω) :
    |f Pbar - bivariatePolyInterp d ξ f Pbar| ≤
      centerLebesgueFactor d Pbar h ξ *
        ((2 : ℝ) ^ d / ((d - 1).factorial : ℝ) *
          cd1Seminorm 2 d (Metric.closedBall Pbar h ∩ Ω) f) *
        h ^ (d + 1) := by
  refine (abs_sub_bivariatePolyInterp_le_sharp hΩ hPbar hh hf huni hξ).trans ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd; rw [Nat.add_sub_cancel]
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hdiv : (Real.sqrt 2) ^ (m + 1) / ((m + 2).factorial : ℝ) ≤
      (2 : ℝ) ^ (m + 1) / (m.factorial : ℝ) :=
    div_le_div₀ (by positivity) (pow_le_pow_left₀ (Real.sqrt_nonneg 2) hsqrt2 (m + 1))
      (Nat.cast_pos.mpr (Nat.factorial_pos m)) (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hdiv (cd1Seminorm_nonneg 2 (m + 1) _ f))
      (centerLebesgueFactor_nonneg (m + 1) Pbar h ξ))
    (pow_nonneg hh.le (m + 2))

/-! ### 4. Full-Rank Characterization, Graded-Lex Ordering, and Discrete Leja Sequences -/

section DiscreteLeja
/-- $\mathbb{P}_d$-unisolvency of a finite planar node family $Y$ is equivalent to injectivity of
the linear map `(RadialBasis.polyEvalMatrix 2 d Y).mulVecLin`. -/
theorem isPolyUnisolventOn_iff_injective_polyEvalMatrix {d N : ℕ} (Y : Fin N → Euc2) :
    IsPolyUnisolventOn 2 d Y ↔ Function.Injective (polyEvalMatrix 2 d Y).mulVecLin := by
  rw [isPolyUnisolventOn_iff, injective_iff_map_eq_zero]; constructor
  · intro huni c hc
    let p : Euc2 → ℝ := ∑ α : MvPolynomial.PrincipalLattice 2 d, c α • Mon2 α.1
    have hp_mem : p ∈ Poly2 d := (Poly2 d).sum_mem fun α _ ↦
      (Poly2 d).smul_mem _ (euclideanMonomial_mem_euclideanPolySubspace α.2)
    have hp_van : ∀ idx : Fin N, p (Y idx) = 0 := fun idx ↦ by
      have hidx := congrFun hc idx
      simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, polyEvalMatrix_apply,
        Pi.zero_apply] at hidx
      simpa only [p, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hidx
    exact funext (Fintype.linearIndependent_iff.mp (linearIndependent_euclideanMonomial 2 d) c
      (huni p hp_mem hp_van))
  · intro hinj p hp hvan
    let c : MvPolynomial.PrincipalLattice 2 d → ℝ := (euclideanPolyBasis 2 d).repr ⟨p, hp⟩
    have hc_eq := hinj c <| funext fun idx ↦ by
      simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, polyEvalMatrix_apply, Pi.zero_apply]
      exact (Finset.sum_congr rfl fun α _ ↦ mul_comm _ _).trans
        ((sum_repr_poly2 hp (Y idx)).trans (hvan idx))
    ext x; rw [← sum_repr_poly2 hp x]
    exact Finset.sum_eq_zero fun α _ ↦ by simp [show c α = 0 from congrFun hc_eq α, c]

/-- **Full-Rank Rectangular Vandermonde Characterization**: a finite family $Y : \mathrm{Fin}\,N
\to \mathbb{R}^2$ is $\mathbb{P}_d$-determining (`IsPolyUnisolventOn 2 d Y`) if and only if
`Matrix.rank (polyEvalMatrix 2 d Y) = (d + 1) * (d + 2) / 2`. -/
theorem isPolyUnisolventOn_iff_rank_polyEvalMatrix {d N : ℕ} (Y : Fin N → Euc2) :
    IsPolyUnisolventOn 2 d Y ↔ Matrix.rank (polyEvalMatrix 2 d Y) = mDim d := by
  rw [isPolyUnisolventOn_iff_injective_polyEvalMatrix]
  let L := (polyEvalMatrix 2 d Y).mulVecLin
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_pi ℝ, MvPolynomial.card_principalLattice 2 d, choose_two_add_eq] at hrn
  change Function.Injective L ↔ Module.finrank ℝ (LinearMap.range L) = mDim d
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]; omega

private def toGrlex : (ℕ × ℕ) ↪ Lex (ℕ × Lex (ℕ × ℕ)) where
  toFun α := toLex (α.1 + α.2, toLex α)
  inj' := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ ofLex.injective (congrArg Prod.snd (ofLex.injective h))
/-- Degree-graded lexicographic (`grlex`) bijection between `Fin ((d + 1) * (d + 2) / 2)` and
`{α : ℕ × ℕ // α.1 + α.2 ≤ d}`, ordered first by total degree $\alpha_1 + \alpha_2$ and then
lexicographically by $(\alpha_1, \alpha_2)$. -/
def grlexBiIndexEquiv (d : ℕ) : Fin (mDim d) ≃ {α : ℕ × ℕ // α.1 + α.2 ≤ d} :=
  orderBiIndexEquiv toGrlex (fun u ↦ ofLex (ofLex u).2) (fun _ ↦ rfl) d
/-- Strict `grlex` monotonicity of `Shepard.grlexBiIndexEquiv`: $i < j$ iff either total degree
strictly increases or total degrees are equal and $(\alpha_1, \alpha_2)$ strictly increases
lexicographically. -/
theorem grlexBiIndexEquiv_lt_iff (d : ℕ) (i j : Fin (mDim d)) :
    i < j ↔
      ((grlexBiIndexEquiv d i).1.1 + (grlexBiIndexEquiv d i).1.2 <
        (grlexBiIndexEquiv d j).1.1 + (grlexBiIndexEquiv d j).1.2) ∨
      ((grlexBiIndexEquiv d i).1.1 + (grlexBiIndexEquiv d i).1.2 =
          (grlexBiIndexEquiv d j).1.1 + (grlexBiIndexEquiv d j).1.2 ∧
        Prod.Lex (· < ·) (· < ·) (grlexBiIndexEquiv d i).1 (grlexBiIndexEquiv d j).1) :=
  (orderBiIndexEquiv_lt_iff toGrlex (fun u ↦ ofLex (ofLex u).2) (fun _ ↦ rfl) d i j).trans
    Prod.Lex.toLex_lt_toLex
/-- Non-decreasing total degree along `Shepard.grlexBiIndexEquiv`. -/
theorem grlexBiIndexEquiv_deg_mono {d : ℕ} {i j : Fin (mDim d)} (hij : i ≤ j) :
    (grlexBiIndexEquiv d i).1.1 + (grlexBiIndexEquiv d i).1.2 ≤
      (grlexBiIndexEquiv d j).1.1 + (grlexBiIndexEquiv d j).1.2 := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · rcases (grlexBiIndexEquiv_lt_iff d i j).mp hlt with hdeg | ⟨heq, -⟩ <;> omega
/-- **Degree-Prefix Characterization of `grlexBiIndexEquiv`**: for every $k \le d$, an index
$i < m_d$ has total degree $\le k$ if and only if $i < m_k = (k + 1)(k + 2) / 2$. -/
theorem grlexBiIndexEquiv_deg_le_iff {k d : ℕ} (hk : k ≤ d) (i : Fin (mDim d)) :
    (grlexBiIndexEquiv d i).1.1 + (grlexBiIndexEquiv d i).1.2 ≤ k ↔ i.1 < mDim k := by
  let S : Finset (Fin (mDim d)) :=
    Finset.univ.filter fun j ↦ (grlexBiIndexEquiv d j).1.1 + (grlexBiIndexEquiv d j).1.2 ≤ k
  let T : Finset (Fin (mDim d)) := Finset.univ.filter fun j ↦ j.1 < mDim k
  have hS_card : S.card = mDim k := by
    rw [← card_biIndexFinset k]
    refine Finset.card_bij (fun j _ ↦ (grlexBiIndexEquiv d j).1)
      (fun j hj ↦ mem_biIndexFinset.mpr (Finset.mem_filter.mp hj).2)
      (fun j₁ _ j₂ _ heq ↦ (grlexBiIndexEquiv d).injective (Subtype.ext heq)) fun α hα ↦ ?_
    have hαk := mem_biIndexFinset.mp hα
    let j := (grlexBiIndexEquiv d).symm ⟨α, hαk.trans hk⟩
    have hj_eq : (grlexBiIndexEquiv d j).1 = α :=
      congrArg Subtype.val ((grlexBiIndexEquiv d).apply_symm_apply _)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_eq.symm ▸ hαk⟩, hj_eq⟩
  have hT_card : T.card = mDim k := by
    have hmk := bivariatePolyDim_mono hk
    have hT_map : T = Finset.univ.map ⟨Fin.castLE hmk, Fin.castLE_injective hmk⟩ := by
      ext j
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
    rw [hT_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hTS : T ⊆ S := fun j hj ↦ by
    by_contra hjS
    have hsub : S ⊆ Finset.Iio j := fun l hl ↦ Finset.mem_Iio.mpr <| by
      by_contra hlj
      exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        (grlexBiIndexEquiv_deg_mono (not_lt.mp hlj)).trans (Finset.mem_filter.mp hl).2⟩)
    have hle := Finset.card_le_card hsub; rw [hS_card, Fin.card_Iio] at hle
    exact (not_lt_of_ge hle) (Finset.mem_filter.mp hj).2
  have hST_eq : T = S := Finset.eq_of_subset_of_card_le hTS (by rw [hS_card, hT_card])
  simpa [S, T] using (Finset.ext_iff.mp hST_eq i).symm
@[simp, grind =] theorem grlexBiIndexEquiv_zero (d : ℕ) (h0 : 0 < mDim d) :
    (grlexBiIndexEquiv d ⟨0, h0⟩).1 = (0, 0) := by
  have hdeg : (grlexBiIndexEquiv d ⟨0, h0⟩).1.1 + (grlexBiIndexEquiv d ⟨0, h0⟩).1.2 ≤ 0 :=
    (grlexBiIndexEquiv_deg_le_iff (Nat.zero_le d) ⟨0, h0⟩).mpr (by norm_num)
  generalize hp : (grlexBiIndexEquiv d ⟨0, h0⟩).1 = p at hdeg ⊢
  rcases p with ⟨a, b⟩; exact Prod.ext (by omega) (by omega)
private lemma orderIso_fin_eq_refl {n : ℕ} (φ : Fin n ≃o Fin n) (a : Fin n) : φ a = a := by
  have hge : ∀ (m : ℕ) (hm : m < n) (ψ : Fin n ≃o Fin n), m ≤ (ψ ⟨m, hm⟩).1 := by
    intro m; induction m with
    | zero => intro _ _; exact Nat.zero_le _
    | succ m ih =>
      intro hm ψ
      exact Nat.succ_le_of_lt ((ih (Nat.lt_of_succ_lt hm) ψ).trans_lt
        (ψ.lt_iff_lt.mpr (Nat.lt_succ_self m)))
  have h1 := hge (φ a).1 (φ a).2 φ.symm
  simp only [Fin.eta, OrderIso.symm_apply_apply] at h1
  exact Fin.ext (le_antisymm h1 (hge a.1 a.2 φ))
/-- **Exact Prefix Consistency of `grlexBiIndexEquiv`**: for every $k \le d$, the first $m_k$
entries of `grlexBiIndexEquiv d` coincide entry-by-entry with `grlexBiIndexEquiv k`. -/
theorem grlexBiIndexEquiv_castLE {k d : ℕ} (hk : k ≤ d) (i : Fin (mDim k)) :
    (grlexBiIndexEquiv d (Fin.castLE (bivariatePolyDim_mono hk) i)).1 =
      (grlexBiIndexEquiv k i).1 := by
  let hmk := bivariatePolyDim_mono hk
  let s_k := (biIndexFinset k).map toGrlex
  have hc_k : s_k.card = mDim k := by rw [Finset.card_map, card_biIndexFinset]
  let iso_k := s_k.orderIsoOfFin hc_k
  let g_fun : Fin (mDim k) → ↥s_k := fun a ↦
    ⟨toGrlex (grlexBiIndexEquiv d (Fin.castLE hmk a)).1, Finset.mem_map.mpr
      ⟨_, mem_biIndexFinset.mpr ((grlexBiIndexEquiv_deg_le_iff hk (Fin.castLE hmk a)).mpr a.2),
        rfl⟩⟩
  have hg_mono : StrictMono g_fun := fun a b hab ↦
    (orderBiIndexEquiv_lt_iff toGrlex (fun u ↦ ofLex (ofLex u).2) (fun _ ↦ rfl) d
      (Fin.castLE hmk a) (Fin.castLE hmk b)).mp hab
  have hg_bij : Function.Bijective g_fun :=
    (Fintype.bijective_iff_injective_and_card g_fun).mpr
      ⟨hg_mono.injective, by rw [Fintype.card_fin, Fintype.card_coe, hc_k]⟩
  let iso_g : Fin (mDim k) ≃o ↥s_k := StrictMono.orderIsoOfSurjective g_fun hg_mono hg_bij.2
  have heq : iso_g i = iso_k i :=
    iso_k.symm.injective (by simpa using orderIso_fin_eq_refl (iso_g.trans iso_k.symm) i)
  exact toGrlex.injective ((congrArg Subtype.val heq).trans
    (emb_orderBiIndexEquiv toGrlex (fun u ↦ ofLex (ofLex u).2) (fun _ ↦ rfl) k i).symm)
/-- Degree-independent `grlex` planar bi-index at rank $r \in \mathbb{N}$. -/
def grlexBiIndexAt (r : ℕ) : ℕ × ℕ := (grlexBiIndexEquiv r ⟨r, lt_bivariatePolyDim_self r⟩).1
/-- Every `grlexBiIndexEquiv d i` agrees with `grlexBiIndexAt i.1`. -/
theorem grlexBiIndexEquiv_eq_grlexBiIndexAt (d : ℕ) (i : Fin (mDim d)) :
    (grlexBiIndexEquiv d i).1 = grlexBiIndexAt i.1 := by
  change _ = (grlexBiIndexEquiv i.1 ⟨i.1, lt_bivariatePolyDim_self i.1⟩).1
  rcases le_total i.1 d with hid | hdi
  · exact grlexBiIndexEquiv_castLE hid ⟨i.1, lt_bivariatePolyDim_self i.1⟩
  · exact (grlexBiIndexEquiv_castLE hdi i).symm
/-- Step-$(r + 1)$ scaled `grlex` Vandermonde submatrix evaluated on `r` previously selected points
`prev` followed by a candidate point `x`. -/
@[expose] noncomputable def discreteLejaStepMatrix (Pbar : Euc2) (h : ℝ) {r : ℕ}
    (prev : Fin r → Euc2) (x : Euc2) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun a b ↦
    bivariateMonomial (grlexBiIndexAt b.1) (h⁻¹ • (Fin.snoc (α := fun _ ↦ Euc2) prev x a - Pbar))
theorem discreteLejaStepMatrix_def (Pbar : Euc2) (h : ℝ) {r : ℕ} (prev : Fin r → Euc2) (x : Euc2) :
    discreteLejaStepMatrix Pbar h prev x =
      Matrix.of fun a b ↦ bivariateMonomial (grlexBiIndexAt b.1)
        (h⁻¹ • (Fin.snoc (α := fun _ ↦ Euc2) prev x a - Pbar)) := rfl
@[simp, grind =] theorem discreteLejaStepMatrix_apply (Pbar : Euc2) (h : ℝ) {r : ℕ}
    (prev : Fin r → Euc2) (x : Euc2) (a b : Fin (r + 1)) :
    discreteLejaStepMatrix Pbar h prev x a b =
      bivariateMonomial (grlexBiIndexAt b.1)
        (h⁻¹ • (Fin.snoc (α := fun _ ↦ Euc2) prev x a - Pbar)) := rfl

private noncomputable def greedyPivotIndex (Pbar : Euc2) (h : ℝ) {N : ℕ} (hN : 0 < N)
    (Y : Fin N → Euc2) {r : ℕ} (prev : Fin r → Euc2) : Fin N :=
  let score : Fin N → ℝ := fun idx ↦ |(discreteLejaStepMatrix Pbar h prev (Y idx)).det|
  let u0 : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  (Finset.univ.filter fun idx ↦ score idx = Finset.univ.sup' u0 score).min' (by
    obtain ⟨idx, hidx, heq⟩ := Finset.exists_mem_eq_sup' u0 score
    exact ⟨idx, Finset.mem_filter.mpr ⟨hidx, heq.symm⟩⟩)
private lemma abs_det_le_greedyPivotIndex (Pbar : Euc2) (h : ℝ) {N : ℕ} (hN : 0 < N)
    (Y : Fin N → Euc2) {r : ℕ} (prev : Fin r → Euc2) (idx : Fin N) :
    |(discreteLejaStepMatrix Pbar h prev (Y idx)).det| ≤
      |(discreteLejaStepMatrix Pbar h prev (Y (greedyPivotIndex Pbar h hN Y prev))).det| := by
  let score : Fin N → ℝ := fun j ↦ |(discreteLejaStepMatrix Pbar h prev (Y j)).det|
  let u0 : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let S : Finset (Fin N) := Finset.univ.filter fun j ↦ score j = Finset.univ.sup' u0 score
  have hS : S.Nonempty := by
    obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup' u0 score
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, heq.symm⟩⟩
  have heq : score (greedyPivotIndex Pbar h hN Y prev) = Finset.univ.sup' u0 score :=
    (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  change score idx ≤ score (greedyPivotIndex Pbar h hN Y prev)
  rw [heq]; exact Finset.le_sup' score (Finset.mem_univ idx)
private noncomputable def lejaPrefixIndices (Pbar : Euc2) (h : ℝ) {N : ℕ} (hN : 0 < N)
    (Y : Fin N → Euc2) : (r : ℕ) → Fin r → Fin N
  | 0 => Fin.elim0
  | r + 1 =>
    let prevIdx := lejaPrefixIndices Pbar h hN Y r
    Fin.snoc (α := fun _ ↦ Fin N) prevIdx (greedyPivotIndex Pbar h hN Y (fun a ↦ Y (prevIdx a)))
private lemma lejaPrefixIndices_castLE (Pbar : Euc2) (h : ℝ) {N : ℕ} (hN : 0 < N)
    (Y : Fin N → Euc2) {r s : ℕ} (hrs : r ≤ s) (a : Fin r) :
    lejaPrefixIndices Pbar h hN Y s (Fin.castLE hrs a) = lejaPrefixIndices Pbar h hN Y r a := by
  induction s with
  | zero => obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hrs; exact a.elim0
  | succ s ih =>
    rcases hrs.eq_or_lt with rfl | hlt
    · rfl
    · have hrs' : r ≤ s := Nat.lt_succ_iff.mp hlt
      have hcast : Fin.castLE hrs a = Fin.castSucc (Fin.castLE hrs' a) := rfl
      rw [hcast, lejaPrefixIndices, Fin.snoc_castSucc, ih hrs']
/-- Sequential greedy discrete Leja pivot indices in `Fin N` maximizing the step Vandermonde
determinant modulus in the `grlex` monomial basis. -/
noncomputable def discreteLejaIndices (d : ℕ) (Pbar : Euc2) (h : ℝ) {N : ℕ} (hN : 0 < N)
    (Y : Fin N → Euc2) : Fin (mDim d) → Fin N := lejaPrefixIndices Pbar h hN Y (mDim d)
private lemma discreteLejaIndices_eq (d : ℕ) (Pbar : Euc2) (h : ℝ) {N : ℕ} (hN : 0 < N)
    (Y : Fin N → Euc2) : discreteLejaIndices d Pbar h hN Y =
      lejaPrefixIndices Pbar h hN Y (mDim d) := rfl
/-- Prefix consistency of `Shepard.discreteLejaIndices`. -/
@[simp] theorem discreteLejaIndices_castLE {k d : ℕ} (hk : k ≤ d) (Pbar : Euc2) (h : ℝ) {N : ℕ}
    (hN : 0 < N) (Y : Fin N → Euc2) (i : Fin (mDim k)) :
    discreteLejaIndices d Pbar h hN Y (Fin.castLE (bivariatePolyDim_mono hk) i) =
      discreteLejaIndices k Pbar h hN Y i :=
  lejaPrefixIndices_castLE Pbar h hN Y (bivariatePolyDim_mono hk) i

/-- Sequential greedy discrete Leja points extracted from a finite candidate tuple $Y$, returning
`0` only in the vacuous empty-candidate case $N = 0$. -/
@[expose] noncomputable def discreteLejaPoints (d : ℕ) (Pbar : Euc2) (h : ℝ) {N : ℕ}
    (Y : Fin N → Euc2) : Fin (mDim d) → Euc2 :=
  if hN : 0 < N then fun i ↦ Y (discreteLejaIndices d Pbar h hN Y i) else 0
theorem discreteLejaPoints_def (d : ℕ) (Pbar : Euc2) (h : ℝ) {N : ℕ} (Y : Fin N → Euc2) :
    discreteLejaPoints d Pbar h Y =
      if hN : 0 < N then fun i ↦ Y (discreteLejaIndices d Pbar h hN Y i) else 0 := rfl
@[simp, grind =] theorem discreteLejaPoints_of_pos (d : ℕ) (Pbar : Euc2) (h : ℝ) {N : ℕ}
    (hN : 0 < N) (Y : Fin N → Euc2) (i : Fin (mDim d)) :
    discreteLejaPoints d Pbar h Y i = Y (discreteLejaIndices d Pbar h hN Y i) := by
  simp [discreteLejaPoints_def, hN]
/-- Every discrete Leja point for $N > 0$ belongs to `Set.range Y`. -/
theorem discreteLejaPoints_mem_range (d : ℕ) (Pbar : Euc2) (h : ℝ) {N : ℕ} (hN : 0 < N)
    (Y : Fin N → Euc2) (i : Fin (mDim d)) : discreteLejaPoints d Pbar h Y i ∈ Set.range Y := by
  rw [discreteLejaPoints_of_pos d Pbar h hN Y i]; exact Set.mem_range_self _
/-- **Nested Sequence Identity of `discreteLejaPoints`**: for every $k \le d$, the first $m_k$
points of `discreteLejaPoints d Pbar h Y` equal `discreteLejaPoints k Pbar h Y`. -/
@[simp] theorem discreteLejaPoints_castLE {k d : ℕ} (hk : k ≤ d) (Pbar : Euc2) (h : ℝ) {N : ℕ}
    (Y : Fin N → Euc2) (i : Fin (mDim k)) :
    discreteLejaPoints d Pbar h Y (Fin.castLE (bivariatePolyDim_mono hk) i) =
      discreteLejaPoints k Pbar h Y i := by
  by_cases hN : 0 < N
  · rw [discreteLejaPoints_of_pos d Pbar h hN Y, discreteLejaPoints_of_pos k Pbar h hN Y,
      discreteLejaIndices_castLE hk Pbar h hN Y i]
  · simp [discreteLejaPoints_def, hN]

/-- Greedy determinant-modulus maximality of each discrete Leja extraction step $r < m_d$. -/
theorem le_abs_det_discreteLejaStep {d : ℕ} (Pbar : Euc2) (h : ℝ) {N : ℕ} (hN : 0 < N)
    (Y : Fin N → Euc2) {r : ℕ} (hr : r + 1 ≤ mDim d) (idx : Fin N) :
    let prev : Fin r → Euc2 :=
      fun a ↦ discreteLejaPoints d Pbar h Y (Fin.castLE (Nat.le_of_succ_le hr) a)
    |(discreteLejaStepMatrix Pbar h prev (Y idx)).det| ≤
      |(discreteLejaStepMatrix Pbar h prev (discreteLejaPoints d Pbar h Y ⟨r, hr⟩)).det| := by
  dsimp only
  have hprev : (fun a : Fin r ↦
      discreteLejaPoints d Pbar h Y (Fin.castLE (Nat.le_of_succ_le hr) a)) =
      fun a ↦ Y (lejaPrefixIndices Pbar h hN Y r a) := funext fun a ↦ by
    rw [discreteLejaPoints_of_pos d Pbar h hN Y, discreteLejaIndices_eq,
      lejaPrefixIndices_castLE Pbar h hN Y (Nat.le_of_succ_le hr) a]
  have hstep : discreteLejaPoints d Pbar h Y ⟨r, hr⟩ =
      Y (greedyPivotIndex Pbar h hN Y (fun a ↦ Y (lejaPrefixIndices Pbar h hN Y r a))) := by
    rw [discreteLejaPoints_of_pos d Pbar h hN Y, discreteLejaIndices_eq]
    have hcast : (⟨r, hr⟩ : Fin (mDim d)) = Fin.castLE hr (Fin.last r) := rfl
    rw [hcast, lejaPrefixIndices_castLE Pbar h hN Y hr (Fin.last r), lejaPrefixIndices,
      Fin.snoc_last]
  rw [hprev, hstep]; exact abs_det_le_greedyPivotIndex Pbar h hN Y _ idx

private lemma det_discreteLejaStepMatrix_eq_mul_one (Pbar : Euc2) {h : ℝ} {r : ℕ}
    (prev : Fin r → Euc2) (x : Euc2) :
    (discreteLejaStepMatrix Pbar h prev x).det =
      (∏ b : Fin (r + 1), (h⁻¹) ^ ((grlexBiIndexAt b.1).1 + (grlexBiIndexAt b.1).2)) *
        (discreteLejaStepMatrix Pbar 1 prev x).det := by
  let D := Matrix.diagonal fun b : Fin (r + 1) ↦
    (h⁻¹) ^ ((grlexBiIndexAt b.1).1 + (grlexBiIndexAt b.1).2)
  have hmat : discreteLejaStepMatrix Pbar h prev x = discreteLejaStepMatrix Pbar 1 prev x * D := by
    ext a b
    rw [Matrix.mul_diagonal, discreteLejaStepMatrix_apply, discreteLejaStepMatrix_apply, inv_one,
      one_smul, bivariateMonomial_smul, mul_comm]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

/-- **Scale Invariance of Discrete Leja Points**: for any $h_1, h_2 > 0$, column scaling by radius
multiplies each step determinant modulus by a positive factor independent of the candidate node, so
`discreteLejaPoints d Pbar h₁ Y = discreteLejaPoints d Pbar h₂ Y`. -/
theorem discreteLejaPoints_eq_of_pos (d : ℕ) (Pbar : Euc2) {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) {N : ℕ} (Y : Fin N → Euc2) :
    discreteLejaPoints d Pbar h₁ Y = discreteLejaPoints d Pbar h₂ Y := by
  suffices h1 : ∀ {h : ℝ}, 0 < h → ∀ (hN : 0 < N) (r : ℕ),
      lejaPrefixIndices Pbar h hN Y r = lejaPrefixIndices Pbar 1 hN Y r by
    by_cases hN : 0 < N
    · exact funext fun i ↦ by
        rw [discreteLejaPoints_of_pos d Pbar h₁ hN Y, discreteLejaPoints_of_pos d Pbar h₂ hN Y,
          discreteLejaIndices_eq, discreteLejaIndices_eq, h1 hh₁ hN, h1 hh₂ hN]
    · simp [discreteLejaPoints_def, hN]
  intro h hh hN r; induction r with
  | zero => rfl
  | succ r ih =>
    simp only [lejaPrefixIndices, ih]; congr 1
    let prev : Fin r → Euc2 := fun a ↦ Y (lejaPrefixIndices Pbar 1 hN Y r a)
    let C : ℝ := ∏ b : Fin (r + 1), (h⁻¹) ^ ((grlexBiIndexAt b.1).1 + (grlexBiIndexAt b.1).2)
    have hC_pos : 0 < C := Finset.prod_pos fun b _ ↦ pow_pos (inv_pos.mpr hh) _
    let score₁ : Fin N → ℝ := fun idx ↦ |(discreteLejaStepMatrix Pbar 1 prev (Y idx)).det|
    let score_h : Fin N → ℝ := fun idx ↦ |(discreteLejaStepMatrix Pbar h prev (Y idx)).det|
    have hscore : ∀ idx, score_h idx = C * score₁ idx := fun idx ↦ by
      dsimp only [score_h, score₁]
      rw [det_discreteLejaStepMatrix_eq_mul_one, abs_mul, abs_of_pos hC_pos]
    let u0 : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    have hsup : Finset.univ.sup' u0 score_h = C * Finset.univ.sup' u0 score₁ := by
      refine le_antisymm (Finset.sup'_le u0 score_h fun idx _ ↦ ?_) ?_
      · rw [hscore idx]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' score₁ (Finset.mem_univ idx)) hC_pos.le
      · obtain ⟨idx, hidx, heq⟩ := Finset.exists_mem_eq_sup' u0 score₁
        rw [heq, ← hscore idx]; exact Finset.le_sup' score_h hidx
    have hfilter : (Finset.univ.filter fun idx ↦ score_h idx = Finset.univ.sup' u0 score_h) =
        (Finset.univ.filter fun idx ↦ score₁ idx = Finset.univ.sup' u0 score₁) := by
      ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hscore idx, hsup]; exact mul_right_inj' hC_pos.ne'
    simp only [greedyPivotIndex]; congr 1

private lemma det_lejaPrefixMatrix_ne_zero {d N : ℕ} (Pbar : Euc2) {h : ℝ} (hh : 0 < h)
    (hN : 0 < N) {Y : Fin N → Euc2} (huni : IsPolyUnisolventOn 2 d Y) :
    ∀ (r : ℕ), r ≤ mDim d →
      (Matrix.of fun a b : Fin r ↦ bivariateMonomial (grlexBiIndexAt b.1)
        (h⁻¹ • (Y (lejaPrefixIndices Pbar h hN Y r a) - Pbar))).det ≠ 0 := by
  intro r; induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr1
    let prev : Fin r → Euc2 := fun a ↦ Y (lejaPrefixIndices Pbar h hN Y r a)
    let M_prev : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.of fun a b ↦ bivariateMonomial (grlexBiIndexAt b.1) (h⁻¹ • (prev a - Pbar))
    have hdet_prev : M_prev.det ≠ 0 := ih (Nat.le_of_succ_le hr1)
    let coeff : Fin (r + 1) → ℝ := fun b ↦ (-1) ^ (r + (b : ℕ)) *
      ((discreteLejaStepMatrix Pbar h prev 0).submatrix Fin.castSucc b.succAbove).det
    let p : Euc2 → ℝ := fun x ↦ (discreteLejaStepMatrix Pbar h prev x).det
    have hp_exp : ∀ x : Euc2, p x = ∑ b : Fin (r + 1),
        coeff b * bivariateMonomial (grlexBiIndexAt b.1) (h⁻¹ • (x - Pbar)) := fun x ↦ by
      dsimp only [p]; rw [Matrix.det_succ_row _ (Fin.last r)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hsub : (discreteLejaStepMatrix Pbar h prev x).submatrix
          (Fin.last r).succAbove b.succAbove =
          (discreteLejaStepMatrix Pbar h prev 0).submatrix Fin.castSucc b.succAbove := by
        ext a c; simp [Fin.succAbove_last]
      rw [hsub, discreteLejaStepMatrix_apply, Fin.snoc_last, Fin.val_last]; dsimp only [coeff]; ring
    have hb_deg : ∀ b : Fin (r + 1), (grlexBiIndexAt b.1).1 + (grlexBiIndexAt b.1).2 ≤ d :=
      fun b ↦ by
        have hlt : b.1 < mDim d := lt_of_lt_of_le b.2 hr1
        rw [← grlexBiIndexEquiv_eq_grlexBiIndexAt d ⟨b.1, hlt⟩]
        exact (grlexBiIndexEquiv d ⟨b.1, hlt⟩).2
    have hp_mem : p ∈ Poly2 d := by
      have hq_mem := sum_mul_bivariateMonomial_mem coeff (fun b ↦ grlexBiIndexAt b.1) hb_deg
      rw [show p = fun x ↦ ∑ b : Fin (r + 1),
        coeff b * bivariateMonomial (grlexBiIndexAt b.1) (h⁻¹ • (x - Pbar)) from funext hp_exp]
      exact comp_smul_sub_mem_poly2 hq_mem h⁻¹ Pbar
    have hcoeff_last : coeff (Fin.last r) ≠ 0 := by
      have hsub_last : (discreteLejaStepMatrix Pbar h prev 0).submatrix
          Fin.castSucc (Fin.last r).succAbove = M_prev := by
        ext a c; simp [M_prev, Fin.succAbove_last]
      dsimp only [coeff]; rw [hsub_last, Fin.val_last]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet_prev
    have hp_ne : p ≠ 0 := fun hp0 ↦ by
      let emb : Fin (r + 1) ↪ MvPolynomial.PrincipalLattice 2 d :=
        { toFun := fun b ↦ ⟨biIndexToFin2 (grlexBiIndexAt b.1), by simpa using hb_deg b⟩
          inj' := fun b₁ b₂ hb ↦ by
            have hlt₁ : b₁.1 < mDim d := lt_of_lt_of_le b₁.2 hr1
            have hlt₂ : b₂.1 < mDim d := lt_of_lt_of_le b₂.2 hr1
            have hv := congrArg Subtype.val hb
            have hpair : grlexBiIndexAt b₁.1 = grlexBiIndexAt b₂.1 :=
              Prod.ext (congrFun hv 0) (congrFun hv 1)
            rw [← grlexBiIndexEquiv_eq_grlexBiIndexAt d ⟨b₁.1, hlt₁⟩,
              ← grlexBiIndexEquiv_eq_grlexBiIndexAt d ⟨b₂.1, hlt₂⟩] at hpair
            exact Fin.ext (Fin.mk.inj ((grlexBiIndexEquiv d).injective (Subtype.ext hpair))) }
      let c_full : MvPolynomial.PrincipalLattice 2 d → ℝ := fun α ↦
        ∑ b ∈ Finset.univ.filter (fun b ↦ emb b = α), coeff b
      have hlin : ∑ α, c_full α • Mon2 α.1 = 0 := by
        ext u; have hu := congrFun hp0 (h • u + Pbar)
        rw [hp_exp, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hh.ne', one_smul] at hu
        rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hfib : ∑ α, c_full α * Mon2 α.1 u =
            ∑ b : Fin (r + 1), coeff b * bivariateMonomial (grlexBiIndexAt b.1) u := by
          simp_rw [c_full, Finset.sum_mul]
          have hf := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (fun b _ ↦ Finset.mem_univ (emb b))
            (fun b : Fin (r + 1) ↦ coeff b * bivariateMonomial (grlexBiIndexAt b.1) u)
          exact (Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun b hb ↦ by
            rw [← (Finset.mem_filter.mp hb).2, bivariateMonomial_eq_euclideanMonomial]; rfl).trans
            hf
        exact hfib.trans hu
      have hall := Fintype.linearIndependent_iff.mp (linearIndependent_euclideanMonomial 2 d)
        c_full hlin (emb (Fin.last r))
      have hfl : (Finset.univ.filter fun b ↦ emb b = emb (Fin.last r)) = {Fin.last r} := by
        ext b; simp [emb.injective.eq_iff]
      simp only [c_full, hfl, Finset.sum_singleton] at hall; exact hcoeff_last hall
    have hex_idx : ∃ idx : Fin N, p (Y idx) ≠ 0 := by
      by_contra hall0; push Not at hall0; exact hp_ne (huni p hp_mem hall0)
    obtain ⟨idx₀, hidx₀⟩ := hex_idx
    have hpos : 0 < |p (Y (greedyPivotIndex Pbar h hN Y prev))| :=
      (abs_pos.mpr hidx₀).trans_le (abs_det_le_greedyPivotIndex Pbar h hN Y prev idx₀)
    have hmat_eq : (Matrix.of fun a b : Fin (r + 1) ↦ bivariateMonomial (grlexBiIndexAt b.1)
        (h⁻¹ • (Y (lejaPrefixIndices Pbar h hN Y (r + 1) a) - Pbar))) =
        discreteLejaStepMatrix Pbar h prev (Y (greedyPivotIndex Pbar h hN Y prev)) := by
      ext a b; rw [Matrix.of_apply, discreteLejaStepMatrix_apply]; congr 2
      cases a using Fin.lastCases with
      | last => simp [lejaPrefixIndices, Fin.snoc_last, prev]
      | cast a => simp [lejaPrefixIndices, Fin.snoc_castSucc, prev]
    rw [hmat_eq]; exact abs_pos.mp hpos

/-- **Unisolvency Guarantee for Greedy Discrete Leja Points**: if a finite candidate tuple
$Y : \mathrm{Fin}\,N \to \mathbb{R}^2$ is $\mathbb{P}_d$-determining (`IsPolyUnisolventOn 2 d Y`)
and $h > 0$, then $N > 0$, every `discreteLejaPoints d Pbar h Y i` lies in `Set.range Y`,
`discreteLejaPoints d Pbar h Y` is injective, and `discreteLejaPoints d Pbar h Y` is unisolvent on
$\mathbb{P}_d(\mathbb{R}^2)$. -/
theorem isPolyUnisolventOn_discreteLejaPoints {d N : ℕ} (Pbar : Euc2) {h : ℝ} (hh : 0 < h)
    {Y : Fin N → Euc2} (huni : IsPolyUnisolventOn 2 d Y) :
    0 < N ∧ (∀ i, discreteLejaPoints d Pbar h Y i ∈ Set.range Y) ∧
      Function.Injective (discreteLejaPoints d Pbar h Y) ∧
      IsPolyUnisolventOn 2 d (discreteLejaPoints d Pbar h Y) := by
  have hcard_le : mDim d ≤ N := by
    have hc := choose_le_card_of_isPolyUnisolventOn huni
    rwa [choose_two_add_eq, Fintype.card_fin] at hc
  have hN : 0 < N := (bivariatePolyDim_pos d).trans_le hcard_le
  have hdet_grlex := det_lejaPrefixMatrix_ne_zero Pbar hh hN huni (mDim d) le_rfl
  let ξ := discreteLejaPoints d Pbar h Y
  let σ : Equiv.Perm (Fin (mDim d)) := (grlexBiIndexEquiv d).trans (lexBiIndexEquiv d).symm
  have hsub : (Matrix.of fun a b : Fin (mDim d) ↦ bivariateMonomial (grlexBiIndexAt b.1)
      (h⁻¹ • (Y (lejaPrefixIndices Pbar h hN Y (mDim d) a) - Pbar))) =
      (bivariateScaledVandermonde d Pbar h ξ).submatrix id σ := by
    ext a b
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, bivariateScaledVandermonde_apply,
      σ, Equiv.trans_apply, Equiv.apply_symm_apply, ← grlexBiIndexEquiv_eq_grlexBiIndexAt]
    congr 2; dsimp only [ξ]; rw [discreteLejaPoints_of_pos d Pbar h hN Y a, discreteLejaIndices_eq]
  rw [hsub] at hdet_grlex
  have hunit_sub : IsUnit ((bivariateScaledVandermonde d Pbar h ξ).submatrix id σ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet_grlex)
  have huni_ξ : IsPolyUnisolventOn 2 d ξ :=
    (isUnit_bivariateScaledVandermonde_iff hh).mp ((isUnit_submatrix_id_perm _ σ).mp hunit_sub)
  exact ⟨hN, discreteLejaPoints_mem_range d Pbar h hN Y,
    injective_of_isPolyUnisolventOn_bivariate huni_ξ, huni_ξ⟩

/-- **Nested Sequence Unisolvency of Discrete Leja Points**: if $Y$ is $\mathbb{P}_d$-determining
and $h > 0$, then for every degree $k \le d$, the prefix of the first $m_k = (k + 1)(k + 2) / 2$
points of `discreteLejaPoints d Pbar h Y` is unisolvent for degree $k$. -/
theorem isPolyUnisolventOn_discreteLejaPoints_prefix {k d N : ℕ} (hk : k ≤ d) (Pbar : Euc2)
    {h : ℝ} (hh : 0 < h) {Y : Fin N → Euc2} (huni : IsPolyUnisolventOn 2 d Y) :
    IsPolyUnisolventOn 2 k
      (fun i : Fin (mDim k) ↦
        discreteLejaPoints d Pbar h Y (Fin.castLE (bivariatePolyDim_mono hk) i)) := by
  have huni_k : IsPolyUnisolventOn 2 k Y := fun p hp hvan ↦
    huni p (monotone_euclideanPolySubspace 2 hk hp) hvan
  rw [funext (discreteLejaPoints_castLE hk Pbar h Y)]
  exact (isPolyUnisolventOn_discreteLejaPoints Pbar hh huni_k).2.2.2

/-- **Pointwise Error Bound for Greedy Discrete Leja Moving Polynomial Interpolation**: combining
`isPolyUnisolventOn_discreteLejaPoints` with `abs_sub_bivariatePolyInterp_le` on any local
$\mathbb{P}_d$-determining candidate set $Y \subset B_h(\overline{P}) \cap \Omega$. -/
theorem abs_sub_bivariatePolyInterp_discreteLejaPoints_le {d N : ℕ} (hd : 1 ≤ d)
    {Ω : Set Euc2} (hΩ : IsConvexBody Ω) {Pbar : Euc2} (hPbar : Pbar ∈ Ω)
    {h : ℝ} (hh : 0 < h) {f : Euc2 → ℝ} (hf : MemCd1 2 d Ω f)
    {Y : Fin N → Euc2} (huni : IsPolyUnisolventOn 2 d Y)
    (hY : ∀ idx, Y idx ∈ Metric.closedBall Pbar h ∩ Ω) :
    let ξ := discreteLejaPoints d Pbar h Y
    |f Pbar - bivariatePolyInterp d ξ f Pbar| ≤
      centerLebesgueFactor d Pbar h ξ *
        ((2 : ℝ) ^ d / ((d - 1).factorial : ℝ) *
          cd1Seminorm 2 d (Metric.closedBall Pbar h ∩ Ω) f) * h ^ (d + 1) := by
  obtain ⟨hN, -, -, huni_ξ⟩ := isPolyUnisolventOn_discreteLejaPoints Pbar hh huni
  refine abs_sub_bivariatePolyInterp_le hd hΩ hPbar hh hf huni_ξ fun i ↦ ?_
  rw [discreteLejaPoints_of_pos d Pbar h hN Y i]; exact hY _

/-- **Intended-Domain Witness on $[0, 1]^2$**: on the planar unit square $\Omega = [0, 1]^2$ with
candidate nodes $Y = \{(0, 0), (1, 0), (0, 1), (1, 1)\}$, center $\overline{P} = (1/2, 1/2)$,
radius $h = 1$, and smooth test function $f(x, y) = x^2 + y^2 \in C^{1,1}(\Omega)$, `Y` is
$\mathbb{P}_1$-determining, `discreteLejaPoints 1 Pbar 1 Y` extracts a unisolvent 3-node Leja
sub-stencil, and `abs_sub_bivariatePolyInterp_discreteLejaPoints_le` holds with
$\lambda_{1,1}(\overline{P}) \ge 1$. -/
theorem movingPolyInterp_unitSquare_witness :
    let Ω : Set Euc2 := planarBox 0 1 0 1
    let Pbar : Euc2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let Y : Fin 4 → Euc2 := ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
      WithLp.toLp 2 ![1, 1]]
    let f : Euc2 → ℝ := fun P ↦ (P 0) ^ 2 + (P 1) ^ 2
    let ξ := discreteLejaPoints 1 Pbar 1 Y
    IsConvexBody Ω ∧ Pbar ∈ Ω ∧ MemCd1 2 1 Ω f ∧ IsPolyUnisolventOn 2 1 Y ∧
      IsPolyUnisolventOn 2 1 ξ ∧ 1 ≤ centerLebesgueFactor 1 Pbar 1 ξ ∧
      |f Pbar - bivariatePolyInterp 1 ξ f Pbar| ≤
        centerLebesgueFactor 1 Pbar 1 ξ *
          (2 * cd1Seminorm 2 1 (Metric.closedBall Pbar 1 ∩ Ω) f) := by
  let Ω : Set Euc2 := planarBox 0 1 0 1
  let Pbar : Euc2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let e₀ : Euc2 := EuclideanSpace.single 0 1
  let e₁ : Euc2 := EuclideanSpace.single 1 1
  let Y : Fin 4 → Euc2 := ![0, e₀, e₁, WithLp.toLp 2 ![1, 1]]
  let f : Euc2 → ℝ := fun P ↦ (P 0) ^ 2 + (P 1) ^ 2
  have hΩ : IsConvexBody Ω := isConvexBody_planarBox (by norm_num) (by norm_num)
  have hPbar : Pbar ∈ Ω := by simp [Ω, Pbar]; norm_num
  have hf_mem : f ∈ Poly2 2 := by
    rw [show f = bivariateMonomial (2, 0) + bivariateMonomial (0, 2) by
      ext P; simp [f, euclideanMonomial_def, Fin.prod_univ_two]]
    exact (Poly2 2).add_mem (bivariateMonomial_mem_euclideanPolySubspace (by omega))
      (bivariateMonomial_mem_euclideanPolySubspace (by omega))
  have hf_cd1 : MemCd1 2 1 Ω f :=
    MemCd1.of_contDiffOn_succ hΩ (contDiff_of_mem_euclideanPolySubspace hf_mem (2 : ℕ)).contDiffOn
  have huni_Y : IsPolyUnisolventOn 2 1 Y := fun p hp hvan ↦ by
    refine isStencilUnisolvent_triangle_fin_two.isPolyUnisolventOn p hp fun y ↦ ?_
    change p y.1 = 0; rcases Finset.mem_insert.mp y.2 with hy | hy
    · rw [hy]; exact hvan 0
    · rcases Finset.mem_insert.mp hy with hy0 | hy1
      · rw [hy0]; exact hvan 1
      · rw [Finset.mem_singleton.mp hy1]; exact hvan 2
  have hY_mem : ∀ idx : Fin 4, Y idx ∈ Metric.closedBall Pbar 1 ∩ Ω := fun idx ↦
    ⟨by rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_le_one]
        fin_cases idx <;> simp [Y, Pbar, e₀, e₁, Real.dist_eq] <;> norm_num,
     by fin_cases idx <;> simp [Ω, Y, e₀, e₁]⟩
  have hleja := isPolyUnisolventOn_discreteLejaPoints Pbar zero_lt_one huni_Y
  have hlam := one_le_centerLebesgueFactor Pbar zero_lt_one hleja.2.2.2
  have herr := abs_sub_bivariatePolyInterp_discreteLejaPoints_le le_rfl hΩ hPbar zero_lt_one
    hf_cd1 huni_Y hY_mem
  dsimp only at herr
  rw [pow_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, one_pow, mul_one] at herr
  exact ⟨hΩ, hPbar, hf_cd1, huni_Y, hleja.2.2.2, hlam, herr⟩
end DiscreteLeja

end Papers.arxiv_2307_07203
