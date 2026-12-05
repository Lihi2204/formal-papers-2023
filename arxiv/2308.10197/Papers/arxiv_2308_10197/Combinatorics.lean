module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somya Singh, Fady Alajaji, and Bahman
   Gharesifard, "Generating Preferential Attachment Graphs via a Pólya Urn with Expanding Colors",
   arXiv:2308.10197v2, https://arxiv.org/abs/2308.10197, DOI: https://doi.org/10.1017/nws.2024.3.
   Original paper copyright (c) 2023 Somya Singh, Fady Alajaji, and Bahman Gharesifard, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Tactic

/-!
# Combinatorial Draw-Time Tuples and Degree-Distribution Identities

Finite combinatorial infrastructure and algebraic normalization identities for Section 3 of
Somya Singh, Fady Alajaji, and Bahman Gharesifard, *Generating Preferential Attachment Graphs via a
Pólya Urn with Expanding Colors* (`main.tex`, lines 256–445).

## Main declarations

- **Draw-time index tuples**: `Papers.arxiv_2308_10197.tupleRange`,
  `Papers.arxiv_2308_10197.unrestrictedDrawTuples`,
  `Papers.arxiv_2308_10197.unrestrictedDrawTuplesEquivPowersetCard`,
  `Papers.arxiv_2308_10197.drawTimeTuples`,
  `Papers.arxiv_2308_10197.drawTimeTuplesOneEquivPowersetCard`,
  `Papers.arxiv_2308_10197.unrestrictedLastDrawTuples`, `Papers.arxiv_2308_10197.lastDrawTuples`,
  `Papers.arxiv_2308_10197.drawTimeTuplesSnocEquiv`,
  `Papers.arxiv_2308_10197.unrestrictedDrawTuples_eq_union`,
  `Papers.arxiv_2308_10197.drawTimeTuples_eq_union`.
- **Closed-form PMF expressions**: `Papers.arxiv_2308_10197.subsetWeight`,
  `Papers.arxiv_2308_10197.pmfFormula`, `Papers.arxiv_2308_10197.sum_subsetWeight_eq_pmfFormula`,
  `Papers.arxiv_2308_10197.pmfFormulaConst`,
  `Papers.arxiv_2308_10197.pmfFormula_const_eq_pmfFormulaConst`,
  `Papers.arxiv_2308_10197.pmfFormulaOne`,
  `Papers.arxiv_2308_10197.pmfFormulaConst_one_eq_pmfFormulaOne`,
  `Papers.arxiv_2308_10197.pmfFormulaOnePrintedPos`,
  `Papers.arxiv_2308_10197.pmfFormulaOnePrintedZero`.
- **Normalization identities**: `Papers.arxiv_2308_10197.normalization_polynomial_identity`,
  `Papers.arxiv_2308_10197.sum_pmfFormulaConst_eq_one`,
  `Papers.arxiv_2308_10197.sum_pmfFormula_eq_one`.

## Source correspondence

Covers `main.tex` Section 3 (lines 256–445):
- Theorem 1 (Eqs. (10)–(11), lines 260–276):
  `Papers.arxiv_2308_10197.drawTimeTuples`, `Papers.arxiv_2308_10197.subsetWeight`,
  `Papers.arxiv_2308_10197.pmfFormula`, `Papers.arxiv_2308_10197.sum_subsetWeight_eq_pmfFormula`.
- Corollary 1 (Eq. (16), lines 335–344):
  `Papers.arxiv_2308_10197.pmfFormulaConst`,
  `Papers.arxiv_2308_10197.pmfFormula_const_eq_pmfFormulaConst`.
- Corollary 2 (Eq. (17), lines 346–354):
  `Papers.arxiv_2308_10197.pmfFormulaOne`,
  `Papers.arxiv_2308_10197.pmfFormulaConst_one_eq_pmfFormulaOne`.
- Set decompositions (Eqs. (18)–(19), lines 370–377):
  `Papers.arxiv_2308_10197.unrestrictedDrawTuples_eq_union`,
  `Papers.arxiv_2308_10197.drawTimeTuples_eq_union`,
  `Papers.arxiv_2308_10197.drawTimeTuplesSnocEquiv`.
- Theorem 2 (Eqs. (20), (22), lines 378–444):
  `Papers.arxiv_2308_10197.normalization_polynomial_identity`,
  `Papers.arxiv_2308_10197.sum_pmfFormulaConst_eq_one`.

## Implementation notes

In Corollary 2, Eq. (17) (`main.tex`, lines 349–350):
1. For $1 \le k \le t - j + 1$ (line 349), $\prod_{p=j}^t$ omits $p \notin \{i_1, \dots, i_k\}$; at
   $t = 2, j = 2, k = 1$, `pmfFormulaOne 2 2 1 = 1 / 3` vs `pmfFormulaOnePrintedPos 2 2 1 = 2 / 3`.
2. For $k = 0$ (line 350), $\frac{2\Gamma(t+1)}{\Gamma(j-1)\prod_{n=j-1}^{t-1}(2n+1)}$ has a pole at
   $j = 1$ and writes $2\Gamma(t+1)$ for $2^{t-j+1}\Gamma(t)$ when $j \ge 2$; at $t = 2, j = 2$,
   `pmfFormulaOne 2 2 0 = 2 / 3` vs `pmfFormulaOnePrintedZero 2 2 = 4 / 3`.
-/

public section

namespace Papers.arxiv_2308_10197

/-! ### Draw-time index tuples and subset equivalences -/

/-- The finite set `{i₀, …, i_{k-1}}` of draw times attained by a `k`-tuple `i : Fin k → ℕ`. -/
def tupleRange {k : ℕ} (i : Fin k → ℕ) : Finset ℕ := Finset.univ.image i

lemma tupleRange_def {k : ℕ} (i : Fin k → ℕ) : tupleRange i = Finset.univ.image i := by rfl

@[simp] lemma mem_tupleRange_iff {k : ℕ} {i : Fin k → ℕ} {p : ℕ} :
    p ∈ tupleRange i ↔ ∃ l : Fin k, i l = p := by simp [tupleRange]

@[simp] lemma tupleRange_zero (i : Fin 0 → ℕ) : tupleRange i = ∅ := by simp [tupleRange]

/-- A strictly increasing `k`-tuple `i : Fin k → ℕ` has range of cardinality `k`. -/
lemma card_tupleRange_of_strictMono {k : ℕ} {i : Fin k → ℕ} (hi : StrictMono i) :
    (tupleRange i).card = k := by
  rw [tupleRange, Finset.card_image_of_injective _ hi.injective, Finset.card_univ, Fintype.card_fin]

@[simp] lemma tupleRange_orderEmbOfFin (S : Finset ℕ) {k : ℕ} (hS : S.card = k) :
    tupleRange (S.orderEmbOfFin hS) = S := Finset.image_orderEmbOfFin_univ S hS

/-- Extending a `k`-tuple `i` at the end by `x` via `Fin.snoc` inserts `x` into `tupleRange i`. -/
lemma tupleRange_snoc {k : ℕ} (i : Fin k → ℕ) (x : ℕ) :
    tupleRange (Fin.snoc i x) = insert x (tupleRange i) := by
  ext p; simp only [mem_tupleRange_iff, Finset.mem_insert]
  exact ⟨fun ⟨l, hp⟩ ↦ hp ▸ Fin.lastCases (Or.inl (by simp)) (fun a ↦ Or.inr ⟨a, by simp⟩) l,
    fun h ↦ h.elim (fun hp ↦ hp ▸ ⟨Fin.last k, by simp⟩)
      fun ⟨a, hp⟩ ↦ hp ▸ ⟨a.castSucc, by simp⟩⟩

/-- All strictly increasing `k`-tuples `i : Fin k → ℕ` taking values in `Finset.Icc j t`. -/
def unrestrictedDrawTuples (j k t : ℕ) : Finset (Fin k → ℕ) :=
  ((Finset.Icc j t).powersetCard k).attach.image fun S a ↦
    S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 a

lemma unrestrictedDrawTuples_def (j k t : ℕ) : unrestrictedDrawTuples j k t =
    ((Finset.Icc j t).powersetCard k).attach.image fun S a ↦
      S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 a := by rfl

@[simp] lemma mem_unrestrictedDrawTuples_iff {j k t : ℕ} {i : Fin k → ℕ} :
    i ∈ unrestrictedDrawTuples j k t ↔ StrictMono i ∧ ∀ a : Fin k, i a ∈ Finset.Icc j t := by
  rw [unrestrictedDrawTuples, Finset.mem_image]; refine ⟨?_, fun ⟨hi, hmem⟩ ↦ ?_⟩
  · rintro ⟨⟨S, hS⟩, _, rfl⟩; have hSub := (Finset.mem_powersetCard.mp hS).1
    exact ⟨(S.orderEmbOfFin _).strictMono, fun a ↦ hSub (Finset.orderEmbOfFin_mem S _ a)⟩
  · have hcard := card_tupleRange_of_strictMono hi
    refine ⟨⟨tupleRange i, Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, hcard⟩⟩,
      Finset.mem_attach _ _,
      (Finset.orderEmbOfFin_unique hcard (fun a ↦ mem_tupleRange_iff.mpr ⟨a, rfl⟩) hi).symm⟩
    rcases mem_tupleRange_iff.mp hx with ⟨a, rfl⟩; exact hmem a

@[simp] lemma unrestrictedDrawTuples_zero (j t : ℕ) :
    unrestrictedDrawTuples j 0 t = {Fin.elim0} := by
  ext i; simp only [mem_unrestrictedDrawTuples_iff, Finset.mem_singleton]
  exact ⟨fun _ ↦ funext fun a ↦ Fin.elim0 a,
    fun h ↦ h ▸ ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩⟩

/-- Canonical equivalence via `tupleRange` between strictly increasing `k`-tuples in `[j, t]` and
`k`-element subsets of `Finset.Icc j t`. -/
def unrestrictedDrawTuplesEquivPowersetCard (j k t : ℕ) :
    unrestrictedDrawTuples j k t ≃ (Finset.Icc j t).powersetCard k where
  toFun i := ⟨tupleRange i.1, by
    rcases mem_unrestrictedDrawTuples_iff.mp i.2 with ⟨hi, hmem⟩
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, card_tupleRange_of_strictMono hi⟩
    rcases mem_tupleRange_iff.mp hx with ⟨a, rfl⟩; exact hmem a⟩
  invFun S := ⟨fun a ↦ S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 a, by
    have hSub := (Finset.mem_powersetCard.mp S.2).1
    exact mem_unrestrictedDrawTuples_iff.mpr
      ⟨(S.1.orderEmbOfFin _).strictMono, fun a ↦ hSub (Finset.orderEmbOfFin_mem S.1 _ a)⟩⟩
  left_inv i := by
    ext a; rcases mem_unrestrictedDrawTuples_iff.mp i.2 with ⟨hi, _⟩
    exact (congr_fun (Finset.orderEmbOfFin_unique (card_tupleRange_of_strictMono hi)
      (fun b ↦ mem_tupleRange_iff.mpr ⟨b, rfl⟩) hi) a).symm
  right_inv S := by ext x; simp

@[simp] lemma coe_unrestrictedDrawTuplesEquivPowersetCard_apply {j k t : ℕ}
    (i : unrestrictedDrawTuples j k t) :
    ((unrestrictedDrawTuplesEquivPowersetCard j k t i : (Finset.Icc j t).powersetCard k) :
      Finset ℕ) = tupleRange i.1 := by rfl

@[simp] lemma coe_unrestrictedDrawTuplesEquivPowersetCard_symm_apply {j k t : ℕ}
    (S : (Finset.Icc j t).powersetCard k) :
    (((unrestrictedDrawTuplesEquivPowersetCard j k t).symm S : unrestrictedDrawTuples j k t) :
      Fin k → ℕ) = fun a ↦ S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 a := by rfl

/-- `tupleRange` restricts to a bijection from `unrestrictedDrawTuples j k t` onto
`(Finset.Icc j t).powersetCard k`. -/
lemma bijOn_tupleRange_unrestrictedDrawTuples (j k t : ℕ) :
    Set.BijOn tupleRange (unrestrictedDrawTuples j k t : Set (Fin k → ℕ))
      ((Finset.Icc j t).powersetCard k : Set (Finset ℕ)) :=
  ⟨fun i hi ↦ (unrestrictedDrawTuplesEquivPowersetCard j k t ⟨i, hi⟩).2, fun i₁ hi₁ i₂ hi₂ h ↦
    congr_arg Subtype.val ((unrestrictedDrawTuplesEquivPowersetCard j k t).injective
      (Subtype.ext h : unrestrictedDrawTuplesEquivPowersetCard j k t ⟨i₁, hi₁⟩ =
        unrestrictedDrawTuplesEquivPowersetCard j k t ⟨i₂, hi₂⟩)),
    fun S hS ↦ ⟨_, ((unrestrictedDrawTuplesEquivPowersetCard j k t).symm ⟨S, hS⟩).2,
      tupleRange_orderEmbOfFin S (Finset.mem_powersetCard.mp hS).2⟩⟩

/-- Image of `unrestrictedDrawTuples j k t` under `tupleRange`. -/
lemma image_tupleRange_unrestrictedDrawTuples (j k t : ℕ) :
    (unrestrictedDrawTuples j k t).image tupleRange = (Finset.Icc j t).powersetCard k :=
  Finset.coe_injective <| (Finset.coe_image).trans
    (bijOn_tupleRange_unrestrictedDrawTuples j k t).image_eq

/-- Cardinality of `unrestrictedDrawTuples j k t`. -/
lemma card_unrestrictedDrawTuples (j k t : ℕ) :
    (unrestrictedDrawTuples j k t).card = (t + 1 - j).choose k := by
  rw [← Fintype.card_coe, Fintype.card_congr (unrestrictedDrawTuplesEquivPowersetCard j k t),
    Fintype.card_coe, Finset.card_powersetCard, Nat.card_Icc]

/-- Valid draw-time `k`-tuples $\mathcal{A}_{j,k}^{(t)}$ for color $c_j$ up to time $t$:
strictly increasing `k`-tuples in `[j, t]` whose first entry is `1` whenever `j = 1` and `0 < k`. -/
def drawTimeTuples (j k t : ℕ) : Finset (Fin k → ℕ) :=
  (unrestrictedDrawTuples j k t).filter fun i ↦ if h : 0 < k then j = 1 → i ⟨0, h⟩ = 1 else True

lemma drawTimeTuples_def (j k t : ℕ) : drawTimeTuples j k t =
    (unrestrictedDrawTuples j k t).filter fun i ↦
      if h : 0 < k then j = 1 → i ⟨0, h⟩ = 1 else True := by rfl

@[simp] lemma mem_drawTimeTuples_iff {j k t : ℕ} {i : Fin k → ℕ} :
    i ∈ drawTimeTuples j k t ↔ StrictMono i ∧ (∀ a : Fin k, i a ∈ Finset.Icc j t) ∧
      (j = 1 → ∀ h : 0 < k, i ⟨0, h⟩ = 1) := by
  rw [drawTimeTuples, Finset.mem_filter, mem_unrestrictedDrawTuples_iff, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_; by_cases hk : 0 < k <;> simp [hk]

/-- Membership characterization for `drawTimeTuples 1 k t` ($j = 1$). -/
lemma mem_drawTimeTuples_one_iff {k t : ℕ} {i : Fin k → ℕ} :
    i ∈ drawTimeTuples 1 k t ↔
      StrictMono i ∧ (∀ a : Fin k, i a ∈ Finset.Icc 1 t) ∧ (∀ h : 0 < k, i ⟨0, h⟩ = 1) := by simp

/-- For `j ≠ 1`, `drawTimeTuples j k t` coincides with `unrestrictedDrawTuples j k t`. -/
lemma drawTimeTuples_eq_unrestricted_of_ne_one {j k t : ℕ} (hj : j ≠ 1) :
    drawTimeTuples j k t = unrestrictedDrawTuples j k t := by ext i; simp [hj]

/-- For `2 ≤ j`, `drawTimeTuples j k t` coincides with `unrestrictedDrawTuples j k t`. -/
lemma drawTimeTuples_eq_unrestricted_of_two_le {j k t : ℕ} (hj : 2 ≤ j) :
    drawTimeTuples j k t = unrestrictedDrawTuples j k t :=
  drawTimeTuples_eq_unrestricted_of_ne_one (by omega)

@[simp] lemma drawTimeTuples_zero (j t : ℕ) : drawTimeTuples j 0 t = {Fin.elim0} := by
  rw [← unrestrictedDrawTuples_zero j t]; ext i
  simp only [mem_drawTimeTuples_iff, mem_unrestrictedDrawTuples_iff, Nat.lt_irrefl,
    IsEmpty.forall_iff, implies_true, and_true]

/-- Equivalence via `tupleRange` between `drawTimeTuples 1 k t` (for `1 ≤ k`) and `k`-element
subsets of `Finset.Icc 1 t` containing `1`. -/
def drawTimeTuplesOneEquivPowersetCard {k t : ℕ} (hk : 1 ≤ k) :
    drawTimeTuples 1 k t ≃ ((Finset.Icc 1 t).powersetCard k).filter (1 ∈ ·) where
  toFun i := ⟨tupleRange i.1, by
    rcases mem_drawTimeTuples_one_iff.mp i.2 with ⟨hi, hmem, hi0⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_,
      card_tupleRange_of_strictMono hi⟩, mem_tupleRange_iff.mpr ⟨⟨0, hk⟩, hi0 hk⟩⟩
    rcases mem_tupleRange_iff.mp hx with ⟨a, rfl⟩; exact hmem a⟩
  invFun S :=
    ⟨fun a ↦ S.1.orderEmbOfFin (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 a, by
      rcases Finset.mem_filter.mp S.2 with ⟨hSpow, h1⟩
      rcases Finset.mem_powersetCard.mp hSpow with ⟨hSub, hcard⟩
      refine mem_drawTimeTuples_one_iff.mpr ⟨(S.1.orderEmbOfFin hcard).strictMono,
        fun a ↦ hSub (Finset.orderEmbOfFin_mem S.1 hcard a), fun hk0 ↦ ?_⟩
      rw [Finset.orderEmbOfFin_zero hcard hk0]
      exact le_antisymm (Finset.min'_le S.1 1 h1)
        (Finset.mem_Icc.mp (hSub (Finset.min'_mem S.1 ⟨1, h1⟩))).1⟩
  left_inv i := by
    ext a; rcases mem_drawTimeTuples_one_iff.mp i.2 with ⟨hi, _, _⟩
    exact (congr_fun (Finset.orderEmbOfFin_unique (card_tupleRange_of_strictMono hi)
      (fun b ↦ mem_tupleRange_iff.mpr ⟨b, rfl⟩) hi) a).symm
  right_inv S := by ext x; simp

@[simp] lemma coe_drawTimeTuplesOneEquivPowersetCard_apply {k t : ℕ} (hk : 1 ≤ k)
    (i : drawTimeTuples 1 k t) :
    ((drawTimeTuplesOneEquivPowersetCard hk i :
      ((Finset.Icc 1 t).powersetCard k).filter (1 ∈ ·)) : Finset ℕ) = tupleRange i.1 := by rfl

@[simp] lemma coe_drawTimeTuplesOneEquivPowersetCard_symm_apply {k t : ℕ} (hk : 1 ≤ k)
    (S : ((Finset.Icc 1 t).powersetCard k).filter (1 ∈ ·)) :
    (((drawTimeTuplesOneEquivPowersetCard hk).symm S : drawTimeTuples 1 k t) : Fin k → ℕ) =
      fun a ↦ S.1.orderEmbOfFin
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 a := by rfl

/-- For `1 ≤ k`, `tupleRange` restricts to a bijection from `drawTimeTuples 1 k t` onto
`{S ∈ (Finset.Icc 1 t).powersetCard k | 1 ∈ S}`. -/
lemma bijOn_tupleRange_drawTimeTuples_one {k t : ℕ} (hk : 1 ≤ k) :
    Set.BijOn tupleRange (drawTimeTuples 1 k t : Set (Fin k → ℕ))
      (((Finset.Icc 1 t).powersetCard k).filter (1 ∈ ·) : Set (Finset ℕ)) :=
  ⟨fun i hi ↦ (drawTimeTuplesOneEquivPowersetCard hk ⟨i, hi⟩).2, fun i₁ hi₁ i₂ hi₂ h ↦
    congr_arg Subtype.val ((drawTimeTuplesOneEquivPowersetCard hk).injective
      (Subtype.ext h : drawTimeTuplesOneEquivPowersetCard hk ⟨i₁, hi₁⟩ =
        drawTimeTuplesOneEquivPowersetCard hk ⟨i₂, hi₂⟩)),
    fun S hS ↦ ⟨_, ((drawTimeTuplesOneEquivPowersetCard hk).symm ⟨S, hS⟩).2,
      tupleRange_orderEmbOfFin S (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2⟩⟩

/-- For `1 ≤ k`, image of `drawTimeTuples 1 k t` under `tupleRange`. -/
lemma image_tupleRange_drawTimeTuples_one {k t : ℕ} (hk : 1 ≤ k) :
    (drawTimeTuples 1 k t).image tupleRange = ((Finset.Icc 1 t).powersetCard k).filter (1 ∈ ·) :=
  Finset.coe_injective <| (Finset.coe_image).trans (bijOn_tupleRange_drawTimeTuples_one hk).image_eq

/-! ### Final-draw tuple sets and step-`t` decompositions -/

/-- Strictly increasing `k`-tuples in `[j, t]` whose final entry equals `t` (empty when `k = 0`). -/
def unrestrictedLastDrawTuples (j : ℕ) : (k : ℕ) → (t : ℕ) → Finset (Fin k → ℕ)
  | 0, _ => ∅
  | m + 1, t => (unrestrictedDrawTuples j (m + 1) t).filter fun i ↦ i (Fin.last m) = t

@[simp] lemma unrestrictedLastDrawTuples_zero (j t : ℕ) :
    unrestrictedLastDrawTuples j 0 t = ∅ := by rfl

lemma unrestrictedLastDrawTuples_succ (j m t : ℕ) :
    unrestrictedLastDrawTuples j (m + 1) t =
      (unrestrictedDrawTuples j (m + 1) t).filter fun i ↦ i (Fin.last m) = t := by rfl

@[simp] lemma mem_unrestrictedLastDrawTuples_iff {j k t : ℕ} {i : Fin k → ℕ} :
    i ∈ unrestrictedLastDrawTuples j k t ↔ ∃ hk : 0 < k, i ∈ unrestrictedDrawTuples j k t ∧
      i ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = t := by
  cases k with
  | zero => simp
  | succ m =>
    rw [unrestrictedLastDrawTuples_succ, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨Nat.succ_pos m, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Draw-time `k`-tuples $\mathcal{B}_{j,k}^{(t)}$ whose final draw is at time `t` (empty when
`k = 0`). -/
def lastDrawTuples (j : ℕ) : (k : ℕ) → (t : ℕ) → Finset (Fin k → ℕ)
  | 0, _ => ∅
  | m + 1, t => (drawTimeTuples j m (t - 1)).image fun i ↦ Fin.snoc i t

@[simp] lemma lastDrawTuples_zero (j t : ℕ) : lastDrawTuples j 0 t = ∅ := by rfl

lemma lastDrawTuples_succ (j m t : ℕ) :
    lastDrawTuples j (m + 1) t = (drawTimeTuples j m (t - 1)).image fun i ↦ Fin.snoc i t := by rfl

@[simp] lemma mem_lastDrawTuples_succ_iff {j m t : ℕ} {i : Fin (m + 1) → ℕ} :
    i ∈ lastDrawTuples j (m + 1) t ↔ ∃ i' ∈ drawTimeTuples j m (t - 1), Fin.snoc i' t = i := by
  rw [lastDrawTuples_succ, Finset.mem_image]

/-- Equivalence via `Fin.snoc · t` between `drawTimeTuples j m (t - 1)` and
`lastDrawTuples j (m + 1) t`. -/
def drawTimeTuplesSnocEquiv (j m t : ℕ) :
    drawTimeTuples j m (t - 1) ≃ lastDrawTuples j (m + 1) t where
  toFun i := ⟨Fin.snoc i.1 t, mem_lastDrawTuples_succ_iff.mpr ⟨i.1, i.2, rfl⟩⟩
  invFun i := ⟨Fin.init i.1, by
    rcases mem_lastDrawTuples_succ_iff.mp i.2 with ⟨i', hi', hsnoc⟩; rwa [← hsnoc, Fin.init_snoc]⟩
  left_inv i := Subtype.ext (by simp only [Fin.init_snoc])
  right_inv i := Subtype.ext (by
    rcases mem_lastDrawTuples_succ_iff.mp i.2 with ⟨i', _, hsnoc⟩
    change Fin.snoc (Fin.init i.1) t = i.1; rw [← hsnoc, Fin.init_snoc])

@[simp] lemma coe_drawTimeTuplesSnocEquiv_apply {j m t : ℕ} (i : drawTimeTuples j m (t - 1)) :
    ((drawTimeTuplesSnocEquiv j m t i : lastDrawTuples j (m + 1) t) : Fin (m + 1) → ℕ) =
      Fin.snoc i.1 t := by rfl

@[simp] lemma coe_drawTimeTuplesSnocEquiv_symm_apply {j m t : ℕ} (i : lastDrawTuples j (m + 1) t) :
    (((drawTimeTuplesSnocEquiv j m t).symm i : drawTimeTuples j m (t - 1)) : Fin m → ℕ) =
      Fin.init i.1 := by rfl

/-- For `1 ≤ t`, `unrestrictedDrawTuples j k (t - 1)` and `unrestrictedLastDrawTuples j k t` are
disjoint. -/
lemma disjoint_unrestrictedDrawTuples_unrestrictedLastDrawTuples {j k t : ℕ} (ht : 1 ≤ t) :
    Disjoint (unrestrictedDrawTuples j k (t - 1)) (unrestrictedLastDrawTuples j k t) := by
  rw [Finset.disjoint_left]; intro i hi₁ hi₂
  rcases mem_unrestrictedLastDrawTuples_iff.mp hi₂ with ⟨hk, _, hlast⟩
  have hle := (Finset.mem_Icc.mp ((mem_unrestrictedDrawTuples_iff.mp hi₁).2
    ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)).2
  omega

/-- Partition of `unrestrictedDrawTuples j k t` into tuples bounded by `t - 1` and tuples ending
at `t`. -/
lemma unrestrictedDrawTuples_eq_union (j k t : ℕ) :
    unrestrictedDrawTuples j k t =
      unrestrictedDrawTuples j k (t - 1) ∪ unrestrictedLastDrawTuples j k t := by
  ext i; rw [Finset.mem_union]
  cases k with
  | zero => simp
  | succ m =>
    rw [unrestrictedLastDrawTuples_succ, Finset.mem_filter]; constructor
    · intro hi; by_cases hlast : i (Fin.last m) = t
      · exact Or.inr ⟨hi, hlast⟩
      · rcases mem_unrestrictedDrawTuples_iff.mp hi with ⟨hmono, hmem⟩
        refine Or.inl (mem_unrestrictedDrawTuples_iff.mpr ⟨hmono, fun a ↦ ?_⟩)
        have ha := Finset.mem_Icc.mp (hmem a)
        have htop := (Finset.mem_Icc.mp (hmem (Fin.last m))).2
        have hale := hmono.monotone (Fin.le_last a)
        exact Finset.mem_Icc.mpr ⟨ha.1, by omega⟩
    · rintro (hi | ⟨hi, _⟩)
      · rcases mem_unrestrictedDrawTuples_iff.mp hi with ⟨hmono, hmem⟩
        exact mem_unrestrictedDrawTuples_iff.mpr ⟨hmono, fun a ↦ by
          have ha := Finset.mem_Icc.mp (hmem a); exact Finset.mem_Icc.mpr ⟨ha.1, by omega⟩⟩
      · exact hi

/-- For `1 ≤ t`, `drawTimeTuples j k (t - 1)` and `lastDrawTuples j k t` are disjoint. -/
lemma disjoint_drawTimeTuples_lastDrawTuples {j k t : ℕ} (ht : 1 ≤ t) :
    Disjoint (drawTimeTuples j k (t - 1)) (lastDrawTuples j k t) := by
  rw [Finset.disjoint_left]; cases k with
  | zero => simp
  | succ m =>
    intro i hi₁ hi₂
    have hle := (Finset.mem_Icc.mp ((mem_drawTimeTuples_iff.mp hi₁).2.1 (Fin.last m))).2
    rcases mem_lastDrawTuples_succ_iff.mp hi₂ with ⟨i', _, hsnoc⟩
    rw [← hsnoc, Fin.snoc_last] at hle; omega

private lemma snoc_strictMono_of_lt_top {m t : ℕ} {i' : Fin m → ℕ}
    (hi' : StrictMono i') (htop : ∀ a : Fin m, i' a < t) : StrictMono (Fin.snoc i' t) := by
  intro a b; refine Fin.lastCases ?_ (fun b₀ ↦ ?_) b
  · refine Fin.lastCases (fun hab ↦ absurd hab (lt_irrefl _)) (fun a₀ _ ↦ ?_) a
    simpa only [Fin.snoc_castSucc, Fin.snoc_last] using htop a₀
  · refine Fin.lastCases (fun hab ↦ absurd (Fin.le_last b₀.castSucc) (not_le.mpr hab))
      (fun a₀ hab ↦ ?_) a
    simpa only [Fin.snoc_castSucc] using hi' (Fin.castSucc_lt_castSucc_iff.mp hab)

/-- Decomposition $\mathcal{A}_{j,k}^{(t)} = \mathcal{A}_{j,k}^{(t-1)} \cup \mathcal{B}_{j,k}^{(t)}$
whenever `j ≤ t` and either `2 ≤ j ∧ 1 ≤ k` or `j = 1 ∧ 2 ≤ k`. -/
lemma drawTimeTuples_eq_union {j k t : ℕ} (hjt : j ≤ t)
    (hjk : (2 ≤ j ∧ 1 ≤ k) ∨ (j = 1 ∧ 2 ≤ k)) :
    drawTimeTuples j k t = drawTimeTuples j k (t - 1) ∪ lastDrawTuples j k t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le
    (show 1 ≤ k by rcases hjk with ⟨_, hk⟩ | ⟨_, hk⟩ <;> omega)
  rw [Nat.add_comm 1 m]; ext i; rw [Finset.mem_union, mem_lastDrawTuples_succ_iff]; constructor
  · intro hi; rcases mem_drawTimeTuples_iff.mp hi with ⟨hmono, hmem, hj1⟩
    by_cases hlast : i (Fin.last m) = t
    · refine Or.inr ⟨Fin.init i, mem_drawTimeTuples_iff.mpr
        ⟨fun a b hab ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hab), fun a ↦ ?_,
          fun hj_eq hm0 ↦ ?_⟩,
        funext fun a ↦ Fin.lastCases (by simp [hlast]) (fun _ ↦ by simp [Fin.init]) a⟩
      · simp only [Fin.init]; have ha := Finset.mem_Icc.mp (hmem a.castSucc)
        have hlt : i a.castSucc < t := hlast ▸ hmono (Fin.castSucc_lt_last a)
        exact Finset.mem_Icc.mpr ⟨ha.1, by omega⟩
      · simpa only [Fin.init, show (⟨0, hm0⟩ : Fin m).castSucc = ⟨0, Nat.succ_pos m⟩ from rfl]
          using hj1 hj_eq (Nat.succ_pos m)
    · refine Or.inl (mem_drawTimeTuples_iff.mpr ⟨hmono, fun a ↦ ?_, hj1⟩)
      have ha := Finset.mem_Icc.mp (hmem a)
      have htop := (Finset.mem_Icc.mp (hmem (Fin.last m))).2
      have hale := hmono.monotone (Fin.le_last a)
      exact Finset.mem_Icc.mpr ⟨ha.1, by omega⟩
  · rintro (hi | ⟨i', hi', rfl⟩)
    · rcases mem_drawTimeTuples_iff.mp hi with ⟨hmono, hmem, hj1⟩
      exact mem_drawTimeTuples_iff.mpr ⟨hmono, fun a ↦ by
        have ha := Finset.mem_Icc.mp (hmem a); exact Finset.mem_Icc.mpr ⟨ha.1, by omega⟩, hj1⟩
    · rcases mem_drawTimeTuples_iff.mp hi' with ⟨hmono', hmem', hj1'⟩
      have ht1 : 1 ≤ t := by rcases hjk with ⟨_, _⟩ | ⟨rfl, _⟩ <;> omega
      refine mem_drawTimeTuples_iff.mpr ⟨snoc_strictMono_of_lt_top hmono' fun a ↦ by
          have := (Finset.mem_Icc.mp (hmem' a)).2; omega,
        fun a ↦ Fin.lastCases (by simp [hjt]) (fun a₀ ↦ by
          rw [Fin.snoc_castSucc]; have ha := Finset.mem_Icc.mp (hmem' a₀)
          exact Finset.mem_Icc.mpr ⟨ha.1, by omega⟩) a,
        fun hj_eq _ ↦ ?_⟩
      rcases hjk with ⟨_, _⟩ | ⟨_, _⟩
      · omega
      · have hm0 : 0 < m := by omega
        rw [show (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = (⟨0, hm0⟩ : Fin m).castSucc from rfl,
          Fin.snoc_castSucc]
        exact hj1' hj_eq hm0

/-! ### Closed-form PMF expressions and specialization identities -/

/-- Trajectory probability weight assigned to a draw-time subset `S ⊆ [j, t]` for color `c_j` up
to time `t` under reinforcement schedule `Δ`. -/
noncomputable def subsetWeight (Δ : ℕ → ℝ) (j t : ℕ) (S : Finset ℕ) : ℝ :=
  ((∏ a ∈ S, (1 + ∑ b ∈ S.filter (· < a), Δ b)) *
    (∏ p ∈ (Finset.Icc j t) \ S,
      ((p - 1 : ℝ) + ∑ l ∈ (Finset.Icc 1 (p - 1)) \ S, Δ l))) /
    (∏ n ∈ Finset.Icc (j - 1) (t - 1), ((n + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 n, Δ m))

lemma subsetWeight_def (Δ : ℕ → ℝ) (j t : ℕ) (S : Finset ℕ) :
    subsetWeight Δ j t S =
      ((∏ a ∈ S, (1 + ∑ b ∈ S.filter (· < a), Δ b)) *
        (∏ p ∈ (Finset.Icc j t) \ S, ((p - 1 : ℝ) + ∑ l ∈ (Finset.Icc 1 (p - 1)) \ S, Δ l))) /
        (∏ n ∈ Finset.Icc (j - 1) (t - 1), ((n + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 n, Δ m)) := by rfl

private noncomputable def subsetWeightNum (Δ : ℕ → ℝ) (j t : ℕ) (S : Finset ℕ) : ℝ :=
  (∏ a ∈ S, (1 + ∑ b ∈ S.filter (· < a), Δ b)) *
    ∏ p ∈ (Finset.Icc j t) \ S, ((p - 1 : ℝ) + ∑ l ∈ (Finset.Icc 1 (p - 1)) \ S, Δ l)

private noncomputable def pmfDenom (Δ : ℕ → ℝ) (j t : ℕ) : ℝ :=
  ∏ n ∈ Finset.Icc (j - 1) (t - 1), ((n + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 n, Δ m)

private lemma subsetWeight_eq_num_div_denom (Δ : ℕ → ℝ) (j t : ℕ) (S : Finset ℕ) :
    subsetWeight Δ j t S = subsetWeightNum Δ j t S / pmfDenom Δ j t := by rfl

/-- Closed-form marginal PMF expression for the draw-count variable $N_{j,t}$ under general
time-varying reinforcements `Δ : ℕ → ℝ`. -/
noncomputable def pmfFormula (Δ : ℕ → ℝ) (j t k : ℕ) : ℝ :=
  if k = 0 then
    (∏ p ∈ Finset.Icc j t, ((p - 1 : ℝ) + ∑ l ∈ Finset.Icc 1 (p - 1), Δ l)) /
      (∏ n ∈ Finset.Icc (j - 1) (t - 1), ((n + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 n, Δ m))
  else
    ∑ i ∈ drawTimeTuples j k t,
      ((∏ a : Fin k, (1 + ∑ b ∈ Finset.univ.filter (· < a), Δ (i b))) *
        (∏ p ∈ (Finset.Icc j t).filter (· ∉ tupleRange i),
          ((p - 1 : ℝ) + ∑ l ∈ (Finset.Icc 1 (p - 1)).filter (· ∉ tupleRange i), Δ l))) /
        (∏ n ∈ Finset.Icc (j - 1) (t - 1), ((n + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 n, Δ m))

@[simp] lemma pmfFormula_zero (Δ : ℕ → ℝ) (j t : ℕ) :
    pmfFormula Δ j t 0 = (∏ p ∈ Finset.Icc j t, ((p - 1 : ℝ) + ∑ l ∈ Finset.Icc 1 (p - 1), Δ l)) /
      (∏ n ∈ Finset.Icc (j - 1) (t - 1), ((n + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 n, Δ m)) := by
  simp [pmfFormula]

/-- Evaluation of `pmfFormula` at positive draw count `k ≠ 0`. -/
lemma pmfFormula_of_ne_zero (Δ : ℕ → ℝ) (j t : ℕ) {k : ℕ} (hk : k ≠ 0) :
    pmfFormula Δ j t k = ∑ i ∈ drawTimeTuples j k t,
      ((∏ a : Fin k, (1 + ∑ b ∈ Finset.univ.filter (· < a), Δ (i b))) *
        (∏ p ∈ (Finset.Icc j t).filter (· ∉ tupleRange i),
          ((p - 1 : ℝ) + ∑ l ∈ (Finset.Icc 1 (p - 1)).filter (· ∉ tupleRange i), Δ l))) /
        (∏ n ∈ Finset.Icc (j - 1) (t - 1), ((n + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 n, Δ m)) := by
  simp [pmfFormula, hk]

lemma pmfFormula_def (Δ : ℕ → ℝ) (j t k : ℕ) :
    pmfFormula Δ j t k = if k = 0 then pmfFormula Δ j t 0 else ∑ i ∈ drawTimeTuples j k t,
      ((∏ a : Fin k, (1 + ∑ b ∈ Finset.univ.filter (· < a), Δ (i b))) *
        (∏ p ∈ (Finset.Icc j t).filter (· ∉ tupleRange i),
          ((p - 1 : ℝ) + ∑ l ∈ (Finset.Icc 1 (p - 1)).filter (· ∉ tupleRange i), Δ l))) /
        (∏ n ∈ Finset.Icc (j - 1) (t - 1), ((n + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 n, Δ m)) := by
  by_cases hk : k = 0 <;> simp [hk, pmfFormula_of_ne_zero]

private lemma subsetWeightNum_tupleRange_eq (Δ : ℕ → ℝ) (j t : ℕ) {k : ℕ} {i : Fin k → ℕ}
    (hi : StrictMono i) : subsetWeightNum Δ j t (tupleRange i) =
      (∏ a : Fin k, (1 + ∑ b ∈ Finset.univ.filter (· < a), Δ (i b))) *
        (∏ p ∈ (Finset.Icc j t).filter (· ∉ tupleRange i),
          ((p - 1 : ℝ) + ∑ l ∈ (Finset.Icc 1 (p - 1)).filter (· ∉ tupleRange i), Δ l)) := by
  have hsdiff : ∀ A : Finset ℕ, A \ tupleRange i = A.filter (· ∉ tupleRange i) :=
    fun A ↦ by ext x; simp
  unfold subsetWeightNum; congr 1
  · rw [tupleRange, Finset.prod_image (fun a _ b _ h ↦ hi.injective h)]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hflt : (Finset.univ.image i).filter (· < i a) = (Finset.univ.filter (· < a)).image i := by
      ext y; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨b, hb⟩, hlt⟩ ↦ ⟨b, hi.lt_iff_lt.mp (hb ▸ hlt), hb⟩,
        fun ⟨b, hlt, hb⟩ ↦ ⟨⟨b, hb⟩, hb ▸ hi hlt⟩⟩
    rw [hflt, Finset.sum_image (fun b₁ _ b₂ _ h ↦ hi.injective h)]
  · rw [hsdiff]; exact Finset.prod_congr rfl fun _ _ ↦ by rw [hsdiff]

private lemma subsetWeightNum_eq_zero_of_one_notMem (Δ : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t)
    {S : Finset ℕ} (h1 : 1 ∉ S) : subsetWeightNum Δ 1 t S = 0 := by
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero
    (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ht⟩, h1⟩) ?_)
  rw [show Finset.Icc 1 (1 - 1) \ S = ∅ by simp, Finset.sum_empty]; norm_num

/-- When `1 ≤ t` and `1 ∉ S`, `subsetWeight Δ 1 t S = 0` because the `p = 1` factor vanishes. -/
lemma subsetWeight_eq_zero_of_one_notMem (Δ : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t)
    {S : Finset ℕ} (h1 : 1 ∉ S) : subsetWeight Δ 1 t S = 0 := by
  rw [subsetWeight_eq_num_div_denom, subsetWeightNum_eq_zero_of_one_notMem Δ ht h1, zero_div]

private lemma sum_subsetWeightNum_powersetCard_pos (Δ : ℕ → ℝ) (j t : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ S ∈ (Finset.Icc j t).powersetCard k, subsetWeightNum Δ j t S = ∑ i ∈ drawTimeTuples j k t,
      (∏ a : Fin k, (1 + ∑ b ∈ Finset.univ.filter (· < a), Δ (i b))) *
        (∏ p ∈ (Finset.Icc j t).filter (· ∉ tupleRange i),
          ((p - 1 : ℝ) + ∑ l ∈ (Finset.Icc 1 (p - 1)).filter (· ∉ tupleRange i), Δ l)) := by
  by_cases hj1 : j = 1
  · subst hj1; rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 t).powersetCard k) (1 ∈ ·)]
    have hzero : ∑ S ∈ ((Finset.Icc 1 t).powersetCard k).filter (fun S ↦ ¬ 1 ∈ S),
        subsetWeightNum Δ 1 t S = 0 := Finset.sum_eq_zero fun S hS ↦ by
      rcases Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1 with ⟨hSub, hcard⟩
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (hcard.symm ▸ hk)
      exact subsetWeightNum_eq_zero_of_one_notMem Δ
        (le_trans (Finset.mem_Icc.mp (hSub hx)).1 (Finset.mem_Icc.mp (hSub hx)).2)
        (Finset.mem_filter.mp hS).2
    rw [hzero, add_zero, ← image_tupleRange_drawTimeTuples_one hk,
      Finset.sum_image fun _ hi₁ _ hi₂ h ↦ (bijOn_tupleRange_drawTimeTuples_one hk).injOn hi₁ hi₂ h]
    exact Finset.sum_congr rfl fun i hi ↦
      subsetWeightNum_tupleRange_eq Δ 1 t (mem_drawTimeTuples_iff.mp hi).1
  · rw [drawTimeTuples_eq_unrestricted_of_ne_one hj1,
      ← image_tupleRange_unrestrictedDrawTuples j k t, Finset.sum_image fun _ hi₁ _ hi₂ h ↦
        (bijOn_tupleRange_unrestrictedDrawTuples j k t).injOn hi₁ hi₂ h]
    exact Finset.sum_congr rfl fun i hi ↦
      subsetWeightNum_tupleRange_eq Δ j t (mem_unrestrictedDrawTuples_iff.mp hi).1

/-- Summing `subsetWeight Δ j t S` over all `k`-element subsets `S ⊆ [j, t]` yields
`pmfFormula Δ j t k`. -/
theorem sum_subsetWeight_eq_pmfFormula (Δ : ℕ → ℝ) (j t k : ℕ) :
    ∑ S ∈ (Finset.Icc j t).powersetCard k, subsetWeight Δ j t S = pmfFormula Δ j t k := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [Finset.powersetCard_zero, Finset.sum_singleton, pmfFormula_zero, subsetWeight]; simp
  · simp_rw [subsetWeight_eq_num_div_denom, ← Finset.sum_div]
    rw [sum_subsetWeightNum_powersetCard_pos Δ j t (Nat.one_le_iff_ne_zero.mpr hk),
      pmfFormula_of_ne_zero Δ j t hk, ← Finset.sum_div]; rfl

private lemma Icc_succ_right_insert {a b : ℕ} (hab : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma pmfDenom_succ (Δ : ℕ → ℝ) {j t : ℕ} (hjt : j ≤ t + 1) (ht : 1 ≤ t) :
    pmfDenom Δ j (t + 1) = ((t + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 t, Δ m) * pmfDenom Δ j t := by
  simp only [pmfDenom, Nat.add_sub_cancel,
    show Finset.Icc (j - 1) t = insert t (Finset.Icc (j - 1) (t - 1)) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.prod_insert (show t ∉ Finset.Icc (j - 1) (t - 1) by simp only [Finset.mem_Icc]; omega)]

private lemma subsetWeightNum_succ_of_subset (Δ : ℕ → ℝ) {j t : ℕ} (hjt : j ≤ t + 1)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc j t) : subsetWeightNum Δ j (t + 1) S =
      ((t : ℝ) + ∑ l ∈ (Finset.Icc 1 t) \ S, Δ l) * subsetWeightNum Δ j t S := by
  have htnot : t + 1 ∉ S := fun h ↦ by have := (Finset.mem_Icc.mp (hS h)).2; omega
  simp only [subsetWeightNum, show Finset.Icc j (t + 1) \ S = insert (t + 1) (Finset.Icc j t \ S) by
    rw [Icc_succ_right_insert hjt, Finset.insert_sdiff_of_notMem _ htnot],
    Finset.prod_insert (by simp : t + 1 ∉ Finset.Icc j t \ S), Nat.add_sub_cancel]
  rw [show ((t + 1 : ℕ) - 1 : ℝ) = (t : ℝ) by push_cast; ring]; ring

private lemma subsetWeightNum_succ_insert (Δ : ℕ → ℝ) {j t : ℕ} (hjt : j ≤ t + 1)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc j t) :
    subsetWeightNum Δ j (t + 1) (insert (t + 1) S) =
      (1 + ∑ b ∈ S, Δ b) * subsetWeightNum Δ j t S := by
  have htnot : t + 1 ∉ S := fun h ↦ by have := (Finset.mem_Icc.mp (hS h)).2; omega
  have hflt : ∀ a ≤ t + 1, (insert (t + 1) S).filter (· < a) = S.filter (· < a) := by
    intro a ha; ext b; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h, hlt⟩ ↦ ⟨h.resolve_left (by omega), hlt⟩, fun ⟨hb, hlt⟩ ↦ ⟨Or.inr hb, hlt⟩⟩
  have hflt_top : S.filter (· < t + 1) = S :=
    Finset.filter_true_of_mem fun x hx ↦ Nat.lt_succ_of_le (Finset.mem_Icc.mp (hS hx)).2
  have hprodS : ∏ a ∈ insert (t + 1) S, (1 + ∑ b ∈ (insert (t + 1) S).filter (· < a), Δ b) =
      (1 + ∑ b ∈ S, Δ b) * ∏ a ∈ S, (1 + ∑ b ∈ S.filter (· < a), Δ b) := by
    rw [Finset.prod_insert htnot, hflt (t + 1) le_rfl, hflt_top]; congr 1
    exact Finset.prod_congr rfl fun a ha ↦ by
      rw [hflt a (Nat.le_succ_of_le (Finset.mem_Icc.mp (hS ha)).2)]
  have hsdiff_eq : ∀ A : Finset ℕ, (∀ x ∈ A, x ≤ t) → A \ insert (t + 1) S = A \ S := by
    intro A hA; ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
    exact ⟨fun ⟨hxA, h⟩ ↦ ⟨hxA, fun hxS ↦ h (Or.inr hxS)⟩,
      fun ⟨hxA, hxS⟩ ↦ ⟨hxA, fun h ↦ h.elim (fun heq ↦ by have := hA x hxA; omega) hxS⟩⟩
  have hsdiff_top : Finset.Icc j (t + 1) \ insert (t + 1) S = Finset.Icc j t \ S := by
    rw [Icc_succ_right_insert hjt, Finset.insert_sdiff_of_mem _ (Finset.mem_insert_self _ _),
      hsdiff_eq _ fun x hx ↦ (Finset.mem_Icc.mp hx).2]
  have hprodComp : ∏ p ∈ Finset.Icc j (t + 1) \ insert (t + 1) S,
        ((p - 1 : ℝ) + ∑ l ∈ Finset.Icc 1 (p - 1) \ insert (t + 1) S, Δ l) =
      ∏ p ∈ Finset.Icc j t \ S, ((p - 1 : ℝ) + ∑ l ∈ Finset.Icc 1 (p - 1) \ S, Δ l) := by
    rw [hsdiff_top]; refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpt : p ≤ t := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hp).1).2
    rw [hsdiff_eq _ fun l hl ↦ le_trans (Finset.mem_Icc.mp hl).2 (Nat.sub_le p 1 |>.trans hpt)]
  simp only [subsetWeightNum, hprodS, hprodComp]; ring

/-- Step recursion for `subsetWeight` when color `c_j` is not drawn at step `t + 1`. -/
lemma subsetWeight_succ_of_subset (Δ : ℕ → ℝ) {j t : ℕ} (hjt : j ≤ t + 1) (ht : 1 ≤ t)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc j t) : subsetWeight Δ j (t + 1) S =
      subsetWeight Δ j t S * (((t : ℝ) + ∑ l ∈ (Finset.Icc 1 t) \ S, Δ l) /
        ((t + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 t, Δ m)) := by
  rw [subsetWeight_eq_num_div_denom, subsetWeight_eq_num_div_denom,
    subsetWeightNum_succ_of_subset Δ hjt hS, pmfDenom_succ Δ hjt ht,
    mul_comm _ (subsetWeightNum ..), mul_comm _ (pmfDenom ..), mul_div_mul_comm]

/-- Step recursion for `subsetWeight` when color `c_j` is drawn at step `t + 1`. -/
lemma subsetWeight_succ_insert (Δ : ℕ → ℝ) {j t : ℕ} (hjt : j ≤ t + 1) (ht : 1 ≤ t)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc j t) : subsetWeight Δ j (t + 1) (insert (t + 1) S) =
      subsetWeight Δ j t S * ((1 + ∑ b ∈ S, Δ b) / ((t + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 t, Δ m)) := by
  rw [subsetWeight_eq_num_div_denom, subsetWeight_eq_num_div_denom,
    subsetWeightNum_succ_insert Δ hjt hS, pmfDenom_succ Δ hjt ht,
    mul_comm _ (subsetWeightNum ..), mul_comm _ (pmfDenom ..), mul_div_mul_comm]

/-- Closed-form marginal PMF expression for the draw-count variable $N_{j,t}$ under constant
reinforcement $\Delta_n = \delta$. -/
noncomputable def pmfFormulaConst (δ : ℝ) (j t k : ℕ) : ℝ :=
  if k = 0 then (∏ p ∈ Finset.Icc j t, (p - 1 : ℝ) * (δ + 1)) /
    (∏ n ∈ Finset.Icc (j - 1) (t - 1), ((δ + 1) * (n : ℝ) + 1))
  else ∑ i ∈ drawTimeTuples j k t, ((∏ a : Fin k, (1 + (a.val : ℝ) * δ)) *
    (∏ p ∈ (Finset.Icc j t).filter (· ∉ tupleRange i),
      ((p - 1 : ℝ) * (δ + 1) - δ * ∑ l : Fin k, if i l ≤ p - 1 then (1 : ℝ) else 0))) /
    (∏ n ∈ Finset.Icc (j - 1) (t - 1), ((δ + 1) * (n : ℝ) + 1))

@[simp] lemma pmfFormulaConst_zero (δ : ℝ) (j t : ℕ) :
    pmfFormulaConst δ j t 0 = (∏ p ∈ Finset.Icc j t, (p - 1 : ℝ) * (δ + 1)) /
      (∏ n ∈ Finset.Icc (j - 1) (t - 1), ((δ + 1) * (n : ℝ) + 1)) := by simp [pmfFormulaConst]

/-- Evaluation of `pmfFormulaConst` at positive draw count `k ≠ 0`. -/
lemma pmfFormulaConst_of_ne_zero (δ : ℝ) (j t : ℕ) {k : ℕ} (hk : k ≠ 0) :
    pmfFormulaConst δ j t k = ∑ i ∈ drawTimeTuples j k t,
      ((∏ a : Fin k, (1 + (a.val : ℝ) * δ)) *
        (∏ p ∈ (Finset.Icc j t).filter (· ∉ tupleRange i),
          ((p - 1 : ℝ) * (δ + 1) - δ * ∑ l : Fin k, if i l ≤ p - 1 then (1 : ℝ) else 0))) /
        (∏ n ∈ Finset.Icc (j - 1) (t - 1), ((δ + 1) * (n : ℝ) + 1)) := by simp [pmfFormulaConst, hk]

lemma pmfFormulaConst_def (δ : ℝ) (j t k : ℕ) :
    pmfFormulaConst δ j t k = if k = 0 then pmfFormulaConst δ j t 0 else
      ∑ i ∈ drawTimeTuples j k t, ((∏ a : Fin k, (1 + (a.val : ℝ) * δ)) *
        (∏ p ∈ (Finset.Icc j t).filter (· ∉ tupleRange i),
          ((p - 1 : ℝ) * (δ + 1) - δ * ∑ l : Fin k, if i l ≤ p - 1 then (1 : ℝ) else 0))) /
        (∏ n ∈ Finset.Icc (j - 1) (t - 1), ((δ + 1) * (n : ℝ) + 1)) := by
  by_cases hk : k = 0 <;> simp [hk, pmfFormulaConst_of_ne_zero]

private lemma card_fin_filter_lt {k : ℕ} (a : Fin k) :
    (Finset.univ.filter (· < a)).card = a.val := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective, show (Finset.univ.filter (· < a)).image
    Fin.val = Finset.range a.val by
      ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨_, hba, heq⟩ ↦ heq ▸ hba, fun hm ↦ ⟨⟨m, lt_trans hm a.isLt⟩, hm, rfl⟩⟩,
    Finset.card_range]

private lemma pmfDenom_const (δ : ℝ) (j t : ℕ) :
    pmfDenom (fun _ ↦ δ) j t = ∏ n ∈ Finset.Icc (j - 1) (t - 1), ((δ + 1) * (n : ℝ) + 1) := by
  unfold pmfDenom; refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring

private lemma const_nonDraw_factor_eq (δ : ℝ) {j t k p : ℕ} (hj : 1 ≤ j)
    {i : Fin k → ℕ} (hi : StrictMono i) (hmem : ∀ l : Fin k, i l ∈ Finset.Icc j t)
    (hp : p ∈ Finset.Icc j t) :
    (p - 1 : ℝ) + (((Finset.Icc 1 (p - 1)).filter (· ∉ tupleRange i)).sum fun _ ↦ δ) =
      (p - 1 : ℝ) * (δ + 1) - δ * ∑ l : Fin k, if i l ≤ p - 1 then (1 : ℝ) else 0 := by
  have hp1 : 1 ≤ p := le_trans hj (Finset.mem_Icc.mp hp).1
  set A : Finset ℕ := Finset.Icc 1 (p - 1)
  set F : Finset (Fin k) := Finset.univ.filter fun l : Fin k ↦ i l ≤ p - 1
  have hsub : F.image i ⊆ A := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
    exact Finset.mem_Icc.mpr ⟨le_trans hj (Finset.mem_Icc.mp (hmem l)).1,
      (Finset.mem_filter.mp hl).2⟩
  have hflt : A.filter (· ∉ tupleRange i) = A \ F.image i := by
    ext x; simp only [Finset.mem_filter, mem_tupleRange_iff, Finset.mem_sdiff, Finset.mem_image, F,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨hxA, hnot⟩ ↦ ⟨hxA, fun ⟨l, _, hlx⟩ ↦ hnot ⟨l, hlx⟩⟩,
      fun ⟨hxA, hnot⟩ ↦ ⟨hxA, fun ⟨l, hlx⟩ ↦ hnot ⟨l, hlx.symm ▸ (Finset.mem_Icc.mp hxA).2, hlx⟩⟩⟩
  have hnat : (A \ F.image i).card + F.card = p - 1 := by
    have hpart := Finset.card_union_of_disjoint (s := A \ F.image i) (t := F.image i)
      Finset.sdiff_disjoint
    rw [Finset.sdiff_union_of_subset hsub, Finset.card_image_of_injective _ hi.injective,
      show A.card = p - 1 by simp [A]] at hpart; exact hpart.symm
  have hcast : ((A \ F.image i).card : ℝ) = (p - 1 : ℝ) - (F.card : ℝ) := by
    have h1 : ((A \ F.image i).card + F.card : ℝ) = ↑(p - 1) := by exact_mod_cast hnat
    rw [Nat.cast_sub hp1, Nat.cast_one] at h1; linarith
  rw [Finset.sum_const, nsmul_eq_mul, hflt, hcast,
    show ∑ l : Fin k, (if i l ≤ p - 1 then (1 : ℝ) else 0) = (F.card : ℝ) by simp [F]]; ring

private lemma const_tuple_num_eq (δ : ℝ) {j t k : ℕ} (hj : 1 ≤ j) {i : Fin k → ℕ}
    (hi : i ∈ drawTimeTuples j k t) :
    (∏ a : Fin k, (1 + ((Finset.univ.filter (· < a)).sum fun _ ↦ δ))) *
        (∏ p ∈ (Finset.Icc j t).filter (· ∉ tupleRange i),
          ((p - 1 : ℝ) + (((Finset.Icc 1 (p - 1)).filter (· ∉ tupleRange i)).sum fun _ ↦ δ))) =
      (∏ a : Fin k, (1 + (a.val : ℝ) * δ)) *
        (∏ p ∈ (Finset.Icc j t).filter (· ∉ tupleRange i),
          ((p - 1 : ℝ) * (δ + 1) - δ * ∑ l : Fin k, if i l ≤ p - 1 then (1 : ℝ) else 0)) := by
  rcases mem_drawTimeTuples_iff.mp hi with ⟨hmono, hmem, _⟩
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun a _ ↦ ?_)
    (Finset.prod_congr rfl fun p hp ↦ const_nonDraw_factor_eq δ hj hmono hmem
      (Finset.mem_filter.mp hp).1)
  rw [Finset.sum_const, card_fin_filter_lt, nsmul_eq_mul]

/-- For constant reinforcement $\Delta_n = \delta$ and `1 ≤ j`, `pmfFormula (fun _ ↦ δ) j t k`
coincides with `pmfFormulaConst δ j t k`. -/
theorem pmfFormula_const_eq_pmfFormulaConst (δ : ℝ) {j t k : ℕ} (hj : 1 ≤ j) :
    pmfFormula (fun _ ↦ δ) j t k = pmfFormulaConst δ j t k := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [pmfFormula_zero, pmfFormulaConst_zero]; refine congrArg₂ (· / ·) ?_ (pmfDenom_const δ j t)
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp1 : 1 ≤ p := le_trans hj (Finset.mem_Icc.mp hp).1
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      Nat.cast_sub hp1, Nat.cast_one]; ring
  · rw [pmfFormula_of_ne_zero _ j t hk, pmfFormulaConst_of_ne_zero _ j t hk]
    exact Finset.sum_congr rfl fun i hi ↦
      congrArg₂ (· / ·) (const_tuple_num_eq δ hj hi) (pmfDenom_const δ j t)

/-- Sharp Gamma-function closed-form PMF expression for unit reinforcement $\Delta_n = 1$. -/
noncomputable def pmfFormulaOne (j t k : ℕ) : ℝ :=
  if k = 0 then if j = 1 then 0 else (2 ^ (t - j + 1) * Real.Gamma (t : ℝ)) /
    (Real.Gamma ((j - 1 : ℕ) : ℝ) * ∏ n ∈ Finset.Icc (j - 1) (t - 1), (2 * (n : ℝ) + 1))
  else ∑ i ∈ drawTimeTuples j k t,
    (Real.Gamma ((k : ℝ) + 1) * ∏ p ∈ (Finset.Icc j t).filter (· ∉ tupleRange i),
      (2 * (p - 1 : ℝ) - ∑ l : Fin k, if i l ≤ p - 1 then (1 : ℝ) else 0)) /
      (∏ n ∈ Finset.Icc (j - 1) (t - 1), (2 * (n : ℝ) + 1))

@[simp] lemma pmfFormulaOne_zero (j t : ℕ) :
    pmfFormulaOne j t 0 = if j = 1 then 0 else (2 ^ (t - j + 1) * Real.Gamma (t : ℝ)) /
      (Real.Gamma ((j - 1 : ℕ) : ℝ) * ∏ n ∈ Finset.Icc (j - 1) (t - 1), (2 * (n : ℝ) + 1)) := by
  simp [pmfFormulaOne]

/-- Evaluation of `pmfFormulaOne` at positive draw count `k ≠ 0`. -/
lemma pmfFormulaOne_of_ne_zero (j t : ℕ) {k : ℕ} (hk : k ≠ 0) :
    pmfFormulaOne j t k = ∑ i ∈ drawTimeTuples j k t,
      (Real.Gamma ((k : ℝ) + 1) * ∏ p ∈ (Finset.Icc j t).filter (· ∉ tupleRange i),
        (2 * (p - 1 : ℝ) - ∑ l : Fin k, if i l ≤ p - 1 then (1 : ℝ) else 0)) /
        (∏ n ∈ Finset.Icc (j - 1) (t - 1), (2 * (n : ℝ) + 1)) := by simp [pmfFormulaOne, hk]

lemma pmfFormulaOne_def (j t k : ℕ) :
    pmfFormulaOne j t k = if k = 0 then pmfFormulaOne j t 0 else ∑ i ∈ drawTimeTuples j k t,
      (Real.Gamma ((k : ℝ) + 1) * ∏ p ∈ (Finset.Icc j t).filter (· ∉ tupleRange i),
        (2 * (p - 1 : ℝ) - ∑ l : Fin k, if i l ≤ p - 1 then (1 : ℝ) else 0)) /
        (∏ n ∈ Finset.Icc (j - 1) (t - 1), (2 * (n : ℝ) + 1)) := by
  by_cases hk : k = 0 <;> simp [hk, pmfFormulaOne_of_ne_zero]

private lemma prod_fin_add_one_eq_gamma (k : ℕ) :
    ∏ a : Fin k, (1 + (a.val : ℝ) * 1) = Real.Gamma ((k : ℝ) + 1) := by
  rw [Real.Gamma_nat_eq_factorial k]; induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ]; push_cast; ring

private lemma prod_Icc_sub_one_mul_factorial {j t : ℕ} (hj2 : 2 ≤ j) (hjt : j ≤ t) :
    (∏ p ∈ Finset.Icc j t, (p - 1 : ℝ)) * ((j - 2).factorial : ℝ) = ((t - 1).factorial : ℝ) := by
  refine Nat.le_induction ?_ (fun m hjm ih ↦ ?_) t hjt
  · rw [Finset.Icc_self, Finset.prod_singleton]
    have hj_sub : j - 1 = (j - 2) + 1 := by omega
    rw [show (j - 1 : ℝ) = ((j - 2 : ℕ) + 1 : ℝ) by
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ j), hj_sub]; push_cast; rfl,
      hj_sub, Nat.factorial_succ]; push_cast; ring
  · rw [Icc_succ_right_insert (by omega),
      Finset.prod_insert (show m + 1 ∉ Finset.Icc j m by simp only [Finset.mem_Icc]; omega),
      mul_assoc, ih]
    have hm_eq : m = (m - 1) + 1 := by omega
    rw [Nat.add_sub_cancel, show ((m + 1 : ℕ) - 1 : ℝ) = (((m - 1) + 1 : ℕ) : ℝ) by
      rw [← hm_eq]; push_cast; ring]
    conv_rhs => rw [hm_eq, Nat.factorial_succ]
    push_cast; ring

/-- For `1 ≤ t` and `1 ≤ j ≤ t`, `pmfFormulaConst 1 j t k` equals the repaired Gamma-function
expression `pmfFormulaOne j t k`. -/
theorem pmfFormulaConst_one_eq_pmfFormulaOne {j t k : ℕ}
    (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) :
    pmfFormulaConst 1 j t k = pmfFormulaOne j t k := by
  have hden : ∏ n ∈ Finset.Icc (j - 1) (t - 1), ((1 + 1 : ℝ) * (n : ℝ) + 1) =
      ∏ n ∈ Finset.Icc (j - 1) (t - 1), (2 * (n : ℝ) + 1) :=
    Finset.prod_congr rfl fun _ _ ↦ by ring
  rcases eq_or_ne k 0 with rfl | hk
  · rw [pmfFormulaConst_zero, pmfFormulaOne_zero, hden]
    by_cases hj1 : j = 1
    · subst hj1; simp only [↓reduceIte]
      rw [Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, ht⟩) (by norm_num), zero_div]
    · simp only [hj1, ↓reduceIte]; have hj2 : 2 ≤ j := by omega
      have hprod2 : ∏ p ∈ Finset.Icc j t, (p - 1 : ℝ) * (1 + 1) =
          2 ^ (t - j + 1) * ∏ p ∈ Finset.Icc j t, (p - 1 : ℝ) := by
        rw [show ∏ p ∈ Finset.Icc j t, (p - 1 : ℝ) * (1 + 1) =
            (∏ p ∈ Finset.Icc j t, (p - 1 : ℝ)) * ∏ _p ∈ Finset.Icc j t, (2 : ℝ) by
          rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by ring,
          Finset.prod_const, show (Finset.Icc j t).card = t - j + 1 by rw [Nat.card_Icc]; omega,
          mul_comm]
      have hGt : Real.Gamma (t : ℝ) = ((t - 1).factorial : ℝ) := by
        rw [show (t : ℝ) = ((t - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (Nat.sub_add_cancel ht).symm,
          Real.Gamma_nat_eq_factorial]
      have hGj : Real.Gamma ((j - 1 : ℕ) : ℝ) = ((j - 2).factorial : ℝ) := by
        rw [show ((j - 1 : ℕ) : ℝ) = ((j - 2 : ℕ) : ℝ) + 1 by
            exact_mod_cast (show j - 1 = (j - 2) + 1 by omega), Real.Gamma_nat_eq_factorial]
      rw [hprod2, show ∏ p ∈ Finset.Icc j t, (p - 1 : ℝ) =
          Real.Gamma (t : ℝ) / Real.Gamma ((j - 1 : ℕ) : ℝ) by
        rw [eq_div_iff (hGj ▸ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), hGt, hGj]
        exact prod_Icc_sub_one_mul_factorial hj2 hjt, mul_div_assoc', div_div]
  · rw [pmfFormulaConst_of_ne_zero 1 j t hk, pmfFormulaOne_of_ne_zero j t hk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hden, prod_fin_add_one_eq_gamma k]; congr 2
    exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- Literal printed positive-`k` expression in the unit-reinforcement specialization (omitting
the exclusion `p ∉ tupleRange i` on the outer product). -/
noncomputable def pmfFormulaOnePrintedPos (j t k : ℕ) : ℝ :=
  ∑ i ∈ drawTimeTuples j k t, (Real.Gamma ((k : ℝ) + 1) * ∏ p ∈ Finset.Icc j t,
    (2 * (p - 1 : ℝ) - ∑ l : Fin k, if i l ≤ p - 1 then (1 : ℝ) else 0)) /
    (∏ n ∈ Finset.Icc (j - 1) (t - 1), (2 * (n : ℝ) + 1))

lemma pmfFormulaOnePrintedPos_def (j t k : ℕ) :
    pmfFormulaOnePrintedPos j t k = ∑ i ∈ drawTimeTuples j k t,
      (Real.Gamma ((k : ℝ) + 1) * ∏ p ∈ Finset.Icc j t,
        (2 * (p - 1 : ℝ) - ∑ l : Fin k, if i l ≤ p - 1 then (1 : ℝ) else 0)) /
        (∏ n ∈ Finset.Icc (j - 1) (t - 1), (2 * (n : ℝ) + 1)) := by rfl

/-- Literal printed `k = 0` expression in the unit-reinforcement specialization. -/
noncomputable def pmfFormulaOnePrintedZero (j t : ℕ) : ℝ :=
  (2 * Real.Gamma ((t : ℝ) + 1)) /
    (Real.Gamma ((j - 1 : ℕ) : ℝ) * ∏ n ∈ Finset.Icc (j - 1) (t - 1), (2 * (n : ℝ) + 1))

lemma pmfFormulaOnePrintedZero_def (j t : ℕ) :
    pmfFormulaOnePrintedZero j t = (2 * Real.Gamma ((t : ℝ) + 1)) /
      (Real.Gamma ((j - 1 : ℕ) : ℝ) * ∏ n ∈ Finset.Icc (j - 1) (t - 1), (2 * (n : ℝ) + 1)) := by rfl

private lemma drawTimeTuples_two_one_two : drawTimeTuples 2 1 2 = {fun _ ↦ 2} := by
  ext i; simp only [mem_drawTimeTuples_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, hmem, _⟩ ↦ funext fun a ↦ by have := Finset.mem_Icc.mp (hmem a); omega, ?_⟩
  rintro rfl; refine ⟨fun a b hab ↦ ?_, fun _ ↦ Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by omega⟩
  fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _)

/-- At `j = 2, t = 2, k = 1`, the repaired formula evaluates to `1 / 3`. -/
theorem pmfFormulaOne_two_two_one : pmfFormulaOne 2 2 1 = 1 / 3 := by
  rw [pmfFormulaOne_of_ne_zero 2 2 one_ne_zero, drawTimeTuples_two_one_two, Finset.sum_singleton,
    Real.Gamma_nat_eq_factorial, show (Finset.Icc 2 2).filter
      (· ∉ tupleRange (fun _ : Fin 1 ↦ 2)) = ∅ by ext x; simp [eq_comm], Finset.prod_empty]
  simp only [Nat.factorial_one, Nat.cast_one, Nat.reduceSub, Finset.Icc_self, Finset.prod_singleton]
  norm_num

/-- At `j = 2, t = 2, k = 1`, the literal printed positive-`k` formula evaluates to `2 / 3`. -/
theorem pmfFormulaOnePrintedPos_two_two_one : pmfFormulaOnePrintedPos 2 2 1 = 2 / 3 := by
  rw [pmfFormulaOnePrintedPos_def, drawTimeTuples_two_one_two, Finset.sum_singleton,
    Real.Gamma_nat_eq_factorial]
  simp only [Nat.factorial_one, Nat.cast_one, Finset.Icc_self, Finset.prod_singleton,
    Nat.reduceSub, Fin.sum_univ_one]; norm_num

/-- Explicit discrepancy between `pmfFormulaOne` and `pmfFormulaOnePrintedPos` at `(2, 2, 1)`. -/
theorem pmfFormulaOne_two_two_one_ne_printed :
    pmfFormulaOne 2 2 1 ≠ pmfFormulaOnePrintedPos 2 2 1 := by
  rw [pmfFormulaOne_two_two_one, pmfFormulaOnePrintedPos_two_two_one]; norm_num

/-- At `j = 2, t = 2, k = 0`, the repaired formula evaluates to `2 / 3`. -/
theorem pmfFormulaOne_two_two_zero : pmfFormulaOne 2 2 0 = 2 / 3 := by
  rw [pmfFormulaOne_zero, show Real.Gamma ((2 : ℕ) : ℝ) = 1 by
    rw [Nat.cast_ofNat]
    simpa only [Nat.cast_one, one_add_one_eq_two, Nat.factorial_one] using
      Real.Gamma_nat_eq_factorial 1]
  simp only [OfNat.ofNat_ne_one, ↓reduceIte, Nat.sub_self, zero_add, pow_one, Nat.reduceSub,
    Nat.cast_one, Real.Gamma_one, Finset.Icc_self, Finset.prod_singleton]; norm_num

/-- At `j = 2, t = 2`, the literal printed `k = 0` formula evaluates to `4 / 3`. -/
theorem pmfFormulaOnePrintedZero_two_two : pmfFormulaOnePrintedZero 2 2 = 4 / 3 := by
  rw [pmfFormulaOnePrintedZero_def, Real.Gamma_nat_eq_factorial]
  simp only [Nat.factorial_two, Nat.cast_ofNat, Nat.reduceSub, Nat.cast_one, Real.Gamma_one,
    Finset.Icc_self, Finset.prod_singleton]; norm_num

/-- Explicit discrepancy between `pmfFormulaOne` and `pmfFormulaOnePrintedZero` at `(2, 2)`. -/
theorem pmfFormulaOne_two_two_zero_ne_printed :
    pmfFormulaOne 2 2 0 ≠ pmfFormulaOnePrintedZero 2 2 := by
  rw [pmfFormulaOne_two_two_zero, pmfFormulaOnePrintedZero_two_two]; norm_num

/-! ### Universal polynomial normalization identity and PMF normalization -/

private lemma subsetWeightNum_succ_add_insert (Δ : ℕ → ℝ) {j t : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc j t) :
    subsetWeightNum Δ j (t + 1) S + subsetWeightNum Δ j (t + 1) (insert (t + 1) S) =
      ((t + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 t, Δ m) * subsetWeightNum Δ j t S := by
  have hS_sub_1t : S ⊆ Finset.Icc 1 t := fun x hx ↦
    Finset.mem_Icc.mpr ⟨le_trans hj (Finset.mem_Icc.mp (hS hx)).1, (Finset.mem_Icc.mp (hS hx)).2⟩
  have := Finset.sum_sdiff (f := Δ) hS_sub_1t
  rw [subsetWeightNum_succ_of_subset Δ (by omega) hS,
    subsetWeightNum_succ_insert Δ (by omega) hS, ← add_mul]; congr 1; linarith

private lemma sum_subsetWeightNum_powerset_eq (Δ : ℕ → ℝ) {j t : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) :
    ∑ S ∈ (Finset.Icc j t).powerset, subsetWeightNum Δ j t S = pmfDenom Δ j t := by
  refine Nat.le_induction ?_ (fun m hjm ih ↦ ?_) t hjt
  · rw [show (Finset.Icc j j).powerset = {∅, {j}} by
        rw [Finset.Icc_self]; ext S; simp [Finset.subset_singleton_iff],
      Finset.sum_pair (Finset.Nonempty.ne_empty ⟨j, Finset.mem_singleton_self j⟩).symm]
    have hsingle : subsetWeightNum Δ j j {j} = 1 := by
      simp [subsetWeightNum, show ({j} : Finset ℕ).filter (· < j) = ∅ by simp]
    rw [show subsetWeightNum Δ j j ∅ = (j - 1 : ℝ) + ∑ l ∈ Finset.Icc 1 (j - 1), Δ l by
        simp [subsetWeightNum], hsingle,
      show pmfDenom Δ j j = ((j - 1 : ℕ) + 1 : ℝ) + ∑ m ∈ Finset.Icc 1 (j - 1), Δ m by
        simp [pmfDenom],
      show ((j - 1 : ℕ) + 1 : ℝ) = (j : ℝ) by exact_mod_cast Nat.sub_add_cancel hj]; ring
  · have hnotMem : m + 1 ∉ Finset.Icc j m := by simp only [Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc j m).powerset
        ((Finset.Icc j m).powerset.image (insert (m + 1))) := Finset.disjoint_left.mpr
      fun S hS₁ hS₂ ↦ by
        rcases Finset.mem_image.mp hS₂ with ⟨S₀, _, rfl⟩
        exact hnotMem (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self (m + 1) S₀))
    have hinj : Set.InjOn (insert (m + 1)) ((Finset.Icc j m).powerset : Set (Finset ℕ)) :=
      fun S₁ hS₁ S₂ hS₂ heq ↦ by
        have h1 : m + 1 ∉ S₁ := fun h ↦ hnotMem (Finset.mem_powerset.mp hS₁ h)
        have h2 : m + 1 ∉ S₂ := fun h ↦ hnotMem (Finset.mem_powerset.mp hS₂ h)
        simpa only [Finset.erase_insert h1, Finset.erase_insert h2] using
          congr_arg (fun T : Finset ℕ ↦ T.erase (m + 1)) heq
    conv_lhs => rw [Icc_succ_right_insert (by omega), Finset.powerset_insert]
    rw [Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun S hS ↦
        subsetWeightNum_succ_add_insert Δ hj hjm (Finset.mem_powerset.mp hS),
      ← Finset.mul_sum, ih, pmfDenom_succ Δ (by omega) (le_trans hj hjm)]

/-- Universal polynomial normalization identity in `δ : ℝ` for `1 ≤ t` and `1 ≤ j ≤ t`. -/
theorem normalization_polynomial_identity (δ : ℝ) {j t : ℕ}
    (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) :
    (∏ p ∈ Finset.Icc j t, (p - 1 : ℝ) * (δ + 1)) +
      ∑ k ∈ Finset.Icc 1 (t - j + 1), ∑ i ∈ drawTimeTuples j k t,
        (∏ a : Fin k, (1 + (a.val : ℝ) * δ)) *
          (∏ p ∈ (Finset.Icc j t).filter (· ∉ tupleRange i),
            ((p - 1 : ℝ) * (δ + 1) - δ * ∑ l : Fin k, if i l ≤ p - 1 then (1 : ℝ) else 0)) =
      ∏ n ∈ Finset.Icc (j - 1) (t - 1), ((δ + 1) * (n : ℝ) + 1) := by
  have hpow := (sum_subsetWeightNum_powerset_eq (fun _ ↦ δ) hj hjt).trans (pmfDenom_const δ j t)
  rw [← hpow, Finset.powerset_card_biUnion,
    Finset.sum_biUnion (fun a _ b _ hab ↦ Finset.disjoint_powersetCard_of_ne hab _ _)]
  have hrange : Finset.range ((Finset.Icc j t).card + 1) = insert 0 (Finset.Icc 1 (t - j + 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc, Nat.card_Icc]
    have := Nat.sub_add_cancel ht; omega
  rw [hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 (t - j + 1))]; congr 1
  · rw [Finset.powersetCard_zero, Finset.sum_singleton]
    simp only [subsetWeightNum, Finset.prod_empty, one_mul, Finset.sdiff_empty]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp1 : 1 ≤ p := le_trans hj (Finset.mem_Icc.mp hp).1
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      Nat.cast_sub hp1, Nat.cast_one]; ring
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [sum_subsetWeightNum_powersetCard_pos (fun _ ↦ δ) j t (Finset.mem_Icc.mp hk).1]
    exact Finset.sum_congr rfl fun i hi ↦ (const_tuple_num_eq δ hj hi).symm

/-- For any nonnegative reinforcement schedule `Δ` (`∀ m, 0 ≤ Δ m`), `1 ≤ t`, and `1 ≤ j ≤ t`,
`pmfFormula Δ j t k` sums to `1` over `0 ≤ k ≤ t - j + 1`. -/
theorem sum_pmfFormula_eq_one {Δ : ℕ → ℝ} (hΔ : ∀ m, 0 ≤ Δ m) {j t : ℕ}
    (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) :
    ∑ k ∈ Finset.Icc 0 (t - j + 1), pmfFormula Δ j t k = 1 := by
  simp_rw [← sum_subsetWeight_eq_pmfFormula]
  have hrange : Finset.Icc 0 (t - j + 1) = Finset.range ((Finset.Icc j t).card + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_range, Nat.card_Icc]
    have := Nat.sub_add_cancel ht; omega
  rw [hrange,
    ← Finset.sum_biUnion (fun a _ b _ hab ↦ Finset.disjoint_powersetCard_of_ne hab _ _),
    ← Finset.powerset_card_biUnion]
  simp_rw [subsetWeight_eq_num_div_denom, ← Finset.sum_div]
  rw [sum_subsetWeightNum_powerset_eq Δ hj hjt]
  refine div_self (ne_of_gt (Finset.prod_pos fun n _ ↦ ?_))
  have := Finset.sum_nonneg fun m (_ : m ∈ Finset.Icc 1 n) ↦ hΔ m
  have := Nat.cast_nonneg (α := ℝ) n; linarith

/-- For `0 ≤ δ`, `1 ≤ t`, and `1 ≤ j ≤ t`, `pmfFormulaConst δ j t k` sums to `1` over
`0 ≤ k ≤ t - j + 1`. -/
theorem sum_pmfFormulaConst_eq_one {δ : ℝ} (hδ : 0 ≤ δ) {j t : ℕ}
    (ht : 1 ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) :
    ∑ k ∈ Finset.Icc 0 (t - j + 1), pmfFormulaConst δ j t k = 1 := by
  simp_rw [← pmfFormula_const_eq_pmfFormulaConst δ hj]
  exact sum_pmfFormula_eq_one (fun _ ↦ hδ) ht hj hjt

end Papers.arxiv_2308_10197
