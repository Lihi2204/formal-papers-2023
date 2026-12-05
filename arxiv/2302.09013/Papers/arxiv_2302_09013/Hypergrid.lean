module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Cassandra Marcussen, "Uniformity
   Testing over Hypergrids with Subcube Conditioning", arXiv:2302.09013 (v1),
   https://arxiv.org/abs/2302.09013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Hypergrid Carrier, Subcube Restrictions, Projections, and Bias Vectors

Foundational domain and probability operations of Xi Chen and Cassandra Marcussen,
*"Uniformity Testing over Hypergrids with Subcube Conditioning"* (`arXiv:2302.09013v1`),
Sections 1.1–1.2, 4.1, and 4.3:

- **Hypergrid carrier**: `Hypergrid m := ∀ i : ι, ZMod (m i)` with `[∀ i, NeZero (m i)]` and
  standing condition `ValidSideLengths m` ($m_i \ge 2$), single-coordinate updates `coordUpdate`,
  maximum alphabet size `maxSide`, and uniform `PMF` `uniformPMF`.
- **Restrictions and projections**: subcube restrictions `Restriction m`, `stars`,
  subcube-conditioned distributions `condPMF`, and marginal projections `projPMF`.
- **Random restrictions**: $\mathcal{S}_\sigma$ (`bernoulliSubsetPMF`), $\mathcal{D}_\sigma(p)$
  (`randRestrictionPMF`), $\mathcal{S}(t)$ (`uniformSubsetPMF`), $\mathcal{D}(t, p)$
  (`fixedSizeRestrictionPMF`), and $\mathcal{D}'(t, p)$ (`seqRestrictionPMF`).
- **Total variation distance and bias vector**: `tvDistPMF`, `tvDistUniform`, pairwise coordinate
  bias `coordBias` ($\mu_i^{c,d}(p)$), and $\ell_2$ bias norm `biasNormSq` / `biasNorm`
  ($\|\mu(p)\|_2$).

## Main declarations

- `Papers.arxiv_2302_09013.Hypergrid`, `Papers.arxiv_2302_09013.ValidSideLengths`,
  `Papers.arxiv_2302_09013.coordUpdate`, `Papers.arxiv_2302_09013.maxSide`,
  `Papers.arxiv_2302_09013.uniformPMF`
- `Papers.arxiv_2302_09013.Restriction`, `Papers.arxiv_2302_09013.stars`,
  `Papers.arxiv_2302_09013.condPMF`, `Papers.arxiv_2302_09013.projPMF`
- `Papers.arxiv_2302_09013.bernoulliSubsetPMF`, `Papers.arxiv_2302_09013.randRestrictionPMF`,
  `Papers.arxiv_2302_09013.uniformSubsetPMF`, `Papers.arxiv_2302_09013.fixedSizeRestrictionPMF`,
  `Papers.arxiv_2302_09013.seqRestriction`, `Papers.arxiv_2302_09013.seqRestrictionPMF`
- `Papers.arxiv_2302_09013.tvDistPMF`, `Papers.arxiv_2302_09013.tvDistUniform`,
  `Papers.arxiv_2302_09013.coordBias`, `Papers.arxiv_2302_09013.biasNormSq`,
  `Papers.arxiv_2302_09013.biasNorm`

## Source correspondence

- Section 1.1–1.3 (`main.tex:152-161, 425-435`): `Hypergrid`, `coordUpdate`, `maxSide`
- Section 1.2 (`main.tex:179-193`): `Restriction`, `stars`, `condPMF`,
  `projPMF`, `bernoulliSubsetPMF`, `randRestrictionPMF`
- Definition `\label{mu-c_definition}` (`main.tex:197-210`): `coordBias`, `biasNormSq`, `biasNorm`
- Section 1.2.2 (`main.tex:317-320`) and Section 4.3 (`main.tex:1027-1064`):
  `uniformSubsetPMF`, `fixedSizeRestrictionPMF`, `seqRestriction`, `seqRestrictionPMF`,
  `map_seqRestriction_eq_fixedSizeRestrictionPMF`, `map_punctureSeq_seqRestrictionPMF`

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2302_09013

open Finset ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### 1. Hypergrid carrier, side-length bounds, and uniform distribution -/

section HypergridCarrier

/-- The finite hypergrid $\mathbb{Z}_M = \prod_{i \in \iota} \mathbb{Z}_{m_i}$ indexed by `ι` with
coordinate side lengths `m : ι → ℕ`. -/
abbrev Hypergrid {ι : Type*} (m : ι → ℕ) : Type _ :=
  ∀ i : ι, ZMod (m i)

/-- Standing hypergrid side-length condition $m_i \ge 2$ for every coordinate $i \in \iota$. -/
def ValidSideLengths {ι : Type*} (m : ι → ℕ) : Prop :=
  ∀ i : ι, 2 ≤ m i

lemma validSideLengths_def {ι : Type*} (m : ι → ℕ) :
    ValidSideLengths m = ∀ i : ι, 2 ≤ m i := by rfl

@[simp, grind =]
lemma validSideLengths_iff {ι : Type*} {m : ι → ℕ} :
    ValidSideLengths m ↔ ∀ i : ι, 2 ≤ m i := by rfl

lemma ValidSideLengths.two_le {ι : Type*} {m : ι → ℕ} (hm : ValidSideLengths m) (i : ι) :
    2 ≤ m i := hm i

lemma ValidSideLengths.pos {ι : Type*} {m : ι → ℕ} (hm : ValidSideLengths m) (i : ι) :
    0 < m i := lt_of_lt_of_le (by norm_num) (hm i)

lemma ValidSideLengths.ne_zero {ι : Type*} {m : ι → ℕ} (hm : ValidSideLengths m) (i : ι) :
    m i ≠ 0 := (hm.pos i).ne'

lemma ValidSideLengths.neZero {ι : Type*} {m : ι → ℕ} (hm : ValidSideLengths m) (i : ι) :
    NeZero (m i) := ⟨hm.ne_zero i⟩

lemma ValidSideLengths.sub {ι : Type*} {m : ι → ℕ} (hm : ValidSideLengths m) (S : Set ι) :
    ValidSideLengths (fun i : S ↦ m i.1) :=
  fun i ↦ hm i.1

/-- Maximum alphabet size $m = \max_{i \in \iota} m_i$ on a finite coordinate set (defaulting to
$2$ when $\iota$ is empty so $m \ge 2$ holds unconditionally under `ValidSideLengths`). -/
def maxSide {ι : Type*} [Fintype ι] (m : ι → ℕ) : ℕ :=
  univ.sup (fun i ↦ m i) ⊔ 2

lemma maxSide_def {ι : Type*} [Fintype ι] (m : ι → ℕ) :
    maxSide m = univ.sup (fun i ↦ m i) ⊔ 2 := by rfl

lemma two_le_maxSide {ι : Type*} [Fintype ι] (m : ι → ℕ) : 2 ≤ maxSide m :=
  le_sup_right

lemma le_maxSide {ι : Type*} [Fintype ι] (m : ι → ℕ) (i : ι) : m i ≤ maxSide m :=
  (Finset.le_sup (f := fun j ↦ m j) (mem_univ i)).trans le_sup_left

lemma maxSide_sub_le {ι : Type*} [Fintype ι] (m : ι → ℕ) (S : Finset ι) :
    maxSide (fun i : S ↦ m i.1) ≤ maxSide m := by
  rw [maxSide_def, sup_le_iff]
  exact ⟨Finset.sup_le fun i _ ↦ le_maxSide m i.1, two_le_maxSide m⟩

/-- Single-coordinate update $x^{(i) \to a}$ replacing the $i$-th coordinate of $x \in \mathbb{Z}_M$
with $a \in \mathbb{Z}_{m_i}$. -/
def coordUpdate {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (x : Hypergrid m) (i : ι) (a : ZMod (m i)) : Hypergrid m :=
  Function.update x i a

lemma coordUpdate_def {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (x : Hypergrid m) (i : ι) (a : ZMod (m i)) :
    coordUpdate x i a = Function.update x i a := by rfl

@[simp, grind =]
lemma coordUpdate_same {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (x : Hypergrid m) (i : ι) (a : ZMod (m i)) :
    coordUpdate x i a i = a := by
  simp [coordUpdate]

@[simp, grind =]
lemma coordUpdate_of_ne {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (x : Hypergrid m) {i j : ι} (a : ZMod (m i)) (h : j ≠ i) :
    coordUpdate x i a j = x j := by
  simp [coordUpdate, h]

@[simp]
lemma coordUpdate_eq_self {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (x : Hypergrid m) (i : ι) :
    coordUpdate x i (x i) = x := by
  simp [coordUpdate]

@[simp]
lemma coordUpdate_idem {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (x : Hypergrid m) (i : ι) (a b : ZMod (m i)) :
    coordUpdate (coordUpdate x i a) i b = coordUpdate x i b := by
  simp [coordUpdate]

lemma card_hypergrid {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ) [∀ i, NeZero (m i)] :
    Fintype.card (Hypergrid m) = ∏ i : ι, m i := by
  change Fintype.card (∀ i : ι, ZMod (m i)) = ∏ i : ι, m i
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ ↦ ZMod.card (m i)

lemma isProbDist_uniformWeight (α : Type*) [Fintype α] [Nonempty α] :
    IsProbDist (fun _ : α ↦ (Fintype.card α : ℝ)⁻¹) := by
  refine ⟨fun _ ↦ by positivity, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The uniform probability mass function $\mathcal{U}$ on a finite nonempty type `α`. -/
noncomputable def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  (isProbDist_uniformWeight α).toPMF

lemma toProbDist_uniformPMF {α : Type*} [Fintype α] [Nonempty α] (x : α) :
    (uniformPMF α).toProbDist x = (Fintype.card α : ℝ)⁻¹ :=
  (isProbDist_uniformWeight α).toReal_toPMF_apply x

@[simp]
lemma toReal_uniformPMF_apply {α : Type*} [Fintype α] [Nonempty α] (x : α) :
    (uniformPMF α x).toReal = (Fintype.card α : ℝ)⁻¹ :=
  (isProbDist_uniformWeight α).toReal_toPMF_apply x

lemma toProbDist_uniformPMF_hypergrid {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (x : Hypergrid m) :
    (uniformPMF (Hypergrid m)).toProbDist x = (∏ i : ι, (m i : ℝ))⁻¹ := by
  rw [toProbDist_uniformPMF, card_hypergrid m, Nat.cast_prod]

end HypergridCarrier

/-! ### 2. Finite PMF expectations and total variation distance -/

section PMFExpectationAndTV

/-- Real-valued expectation $\mathbb{E}_{x \sim p}[f(x)] = \sum_x p(x)\,f(x)$ over a `PMF` on a
finite type. -/
noncomputable def expectPMF {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ x : α, p.toProbDist x * f x

lemma expectPMF_def {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    expectPMF p f = ∑ x : α, p.toProbDist x * f x := by rfl

@[simp]
lemma expectPMF_const {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) :
    expectPMF p (fun _ ↦ c) = c := by
  rw [expectPMF_def, ← Finset.sum_mul, p.isProbDist_toProbDist.sum_eq_one, one_mul]

lemma expectPMF_add {α : Type*} [Fintype α] (p : PMF α) (f g : α → ℝ) :
    expectPMF p (fun x ↦ f x + g x) = expectPMF p f + expectPMF p g := by
  simp only [expectPMF_def, mul_add, Finset.sum_add_distrib]

lemma expectPMF_sub {α : Type*} [Fintype α] (p : PMF α) (f g : α → ℝ) :
    expectPMF p (fun x ↦ f x - g x) = expectPMF p f - expectPMF p g := by
  simp only [expectPMF_def, mul_sub, Finset.sum_sub_distrib]

lemma expectPMF_const_mul {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) (f : α → ℝ) :
    expectPMF p (fun x ↦ c * f x) = c * expectPMF p f := by
  rw [expectPMF_def, expectPMF_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma expectPMF_nonneg {α : Type*} [Fintype α] (p : PMF α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ expectPMF p f :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (p.toProbDist_nonneg x) (hf x)

lemma expectPMF_mono {α : Type*} [Fintype α] (p : PMF α) {f g : α → ℝ}
    (hfg : ∀ x, f x ≤ g x) : expectPMF p f ≤ expectPMF p g :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hfg x) (p.toProbDist_nonneg x)

lemma expectPMF_le_of_le {α : Type*} [Fintype α] (p : PMF α) {f : α → ℝ} {B : ℝ}
    (hB : ∀ x, f x ≤ B) : expectPMF p f ≤ B :=
  (expectPMF_mono p hB).trans_eq (expectPMF_const p B)

/-- Event probability $\Pr_{x \sim p}[x \in E] = \sum_{x \in E} p(x)$ on a finite set. -/
noncomputable def probEvent {α : Type*} (p : PMF α) (E : Finset α) : ℝ :=
  ∑ x ∈ E, p.toProbDist x

lemma probEvent_def {α : Type*} (p : PMF α) (E : Finset α) :
    probEvent p E = ∑ x ∈ E, p.toProbDist x := by rfl

lemma probEvent_eq_expectPMF {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) (E : Finset α) :
    probEvent p E = expectPMF p (fun x ↦ if x ∈ E then 1 else 0) := by
  rw [probEvent_def, expectPMF_def]
  simp [Finset.sum_ite_mem]

lemma probEvent_nonneg {α : Type*} (p : PMF α) (E : Finset α) :
    0 ≤ probEvent p E :=
  Finset.sum_nonneg fun x _ ↦ p.toProbDist_nonneg x

lemma probEvent_le_one {α : Type*} (p : PMF α) (E : Finset α) :
    probEvent p E ≤ 1 := by
  rw [probEvent_def]
  simp_rw [PMF.toProbDist_apply]
  rw [← ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x)]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using (sum_le_tsum (f := p) E).trans_eq p.tsum_coe)

lemma toProbDist_map {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (g : α → β) (b : β) :
    (p.map g).toProbDist b = ∑ a ∈ univ.filter (fun a ↦ g a = b), p.toProbDist a := by
  rw [PMF.toProbDist_apply, PMF.map_apply, tsum_fintype, Finset.sum_filter]
  rw [ENNReal.toReal_sum (fun a _ ↦ by split_ifs <;> simp [p.apply_ne_top a])]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : g a = b
  · subst h; simp [PMF.toProbDist_apply]
  · have h' : b ≠ g a := Ne.symm h
    simp [h, h']

lemma expectPMF_bind {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : α → PMF β) (f : β → ℝ) :
    expectPMF (p.bind q) f = expectPMF p (fun a ↦ expectPMF (q a) f) := by
  simp only [expectPMF_def, PMF.toProbDist_apply, PMF.bind_apply, tsum_fintype]
  have hterm (b : β) : (∑ a : α, p a * q a b).toReal * f b =
      ∑ a : α, (p a).toReal * ((q a b).toReal * f b) := by
    rw [ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a)
      ((q a).apply_ne_top b)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [ENNReal.toReal_mul, mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm

lemma expectPMF_map {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (g : α → β) (f : β → ℝ) :
    expectPMF (p.map g) f = expectPMF p (fun a ↦ f (g a)) := by
  rw [← PMF.bind_pure_comp, expectPMF_bind]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [Function.comp_apply]
  congr 1
  classical
  rw [expectPMF_def, Finset.sum_eq_single (g a)]
  · simp [PMF.toProbDist_apply]
  · intro b _ hb; simp [PMF.toProbDist_apply, hb]
  · intro h; exact absurd (mem_univ (g a)) h

/-- Normalized total variation distance $d_{\mathrm{TV}}(p, q) = \frac{1}{2}\sum_x |p(x) - q(x)|$
between two `PMF`s on a finite type, built on `ProbabilityTheory.tvDistVec`. -/
noncomputable def tvDistPMF {α : Type*} [Fintype α] (p q : PMF α) : ℝ :=
  tvDistVec p.toProbDist q.toProbDist

lemma tvDistPMF_def {α : Type*} [Fintype α] (p q : PMF α) :
    tvDistPMF p q = (1 / 2 : ℝ) * ∑ x : α, |p.toProbDist x - q.toProbDist x| := by
  rw [tvDistPMF, tvDistVec_apply]

lemma tvDistPMF_nonneg {α : Type*} [Fintype α] (p q : PMF α) : 0 ≤ tvDistPMF p q :=
  tvDistVec_nonneg _ _

lemma tvDistPMF_le_one {α : Type*} [Fintype α] (p q : PMF α) : tvDistPMF p q ≤ 1 :=
  tvDistVec_le_one p.isProbDist_toProbDist q.isProbDist_toProbDist

@[simp, grind =]
lemma tvDistPMF_self {α : Type*} [Fintype α] (p : PMF α) : tvDistPMF p p = 0 :=
  tvDistVec_self _

lemma tvDistPMF_comm {α : Type*} [Fintype α] (p q : PMF α) : tvDistPMF p q = tvDistPMF q p :=
  tvDistVec_comm _ _

lemma tvDistPMF_triangle {α : Type*} [Fintype α] (p r q : PMF α) :
    tvDistPMF p q ≤ tvDistPMF p r + tvDistPMF r q :=
  tvDistVec_triangle _ _ _

/-- Bridge from `tvDistPMF` to `ProbabilityTheory.probTvDist` of the induced measures. -/
lemma tvDistPMF_eq_probTvDist {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) :
    tvDistPMF p q = probTvDist p.toMeasure q.toMeasure := by
  have h := tvDistVec_eq_probTvDist p.isProbDist_toProbDist q.isProbDist_toProbDist
  rwa [p.toPMF_toProbDist, q.toPMF_toProbDist] at h

/-- Total variation distance $d_{\mathrm{TV}}(p, \mathcal{U})$ from the uniform distribution on a
finite nonempty type. -/
noncomputable def tvDistUniform {α : Type*} [Fintype α] [Nonempty α] (p : PMF α) : ℝ :=
  tvDistPMF p (uniformPMF α)

lemma tvDistUniform_def {α : Type*} [Fintype α] [Nonempty α] (p : PMF α) :
    tvDistUniform p = tvDistPMF p (uniformPMF α) := by rfl

@[simp]
lemma tvDistUniform_uniform {α : Type*} [Fintype α] [Nonempty α] :
    tvDistUniform (uniformPMF α) = 0 :=
  tvDistPMF_self _

lemma tvDistUniform_nonneg {α : Type*} [Fintype α] [Nonempty α] (p : PMF α) :
    0 ≤ tvDistUniform p :=
  tvDistPMF_nonneg _ _

lemma tvDistUniform_le_one {α : Type*} [Fintype α] [Nonempty α] (p : PMF α) :
    tvDistUniform p ≤ 1 :=
  tvDistPMF_le_one _ _

end PMFExpectationAndTV

/-! ### 3. Projections, subcube restrictions, and subcube-conditioned distributions -/

section RestrictionsAndProjections

/-- Marginal projection $p_S$ of a distribution $p$ on `Hypergrid m` onto a subset of coordinates
`S : Finset ι`. -/
noncomputable def projPMF {ι : Type*} {m : ι → ℕ} (S : Finset ι) (p : PMF (Hypergrid m)) :
    PMF (Hypergrid (fun i : S ↦ m i.1)) :=
  p.map (fun x (i : S) ↦ x i.1)

lemma projPMF_def {ι : Type*} {m : ι → ℕ} (S : Finset ι) (p : PMF (Hypergrid m)) :
    projPMF S p = p.map (fun x (i : S) ↦ x i.1) := by rfl

lemma toProbDist_projPMF {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (S : Finset ι) (p : PMF (Hypergrid m))
    (u : Hypergrid (fun i : S ↦ m i.1)) :
    (projPMF S p).toProbDist u =
      ∑ x ∈ univ.filter (fun x : Hypergrid m ↦ (fun i : S ↦ x i.1) = u), p.toProbDist x :=
  toProbDist_map p (fun x (i : S) ↦ x i.1) u

/-- A subcube restriction $\rho \in \prod_{i \in \iota} (\mathbb{Z}_{m_i} \cup \{*\})$, where
`none` represents $*$ (a free coordinate) and `some a` fixes coordinate $i$ to $a$. -/
abbrev Restriction {ι : Type*} (m : ι → ℕ) : Type _ :=
  ∀ i : ι, Option (ZMod (m i))

/-- The set $\mathrm{stars}(\rho) = \{i \in \iota : \rho_i = *\}$ of free coordinates of a
restriction $\rho$. -/
def stars {ι : Type*} [Fintype ι] {m : ι → ℕ} (ρ : Restriction m) : Finset ι :=
  univ.filter (fun i ↦ (ρ i).isNone)

lemma stars_def {ι : Type*} [Fintype ι] {m : ι → ℕ} (ρ : Restriction m) :
    stars ρ = univ.filter (fun i ↦ (ρ i).isNone) := by rfl

@[simp, grind =]
lemma mem_stars_iff {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (ρ : Restriction m) (i : ι) :
    i ∈ stars ρ ↔ ρ i = none := by
  simp [stars]

/-- Constructing a restriction $\rho(S, x)$ with free coordinates $S$ (`none`) and fixed
coordinates $x_i$ (`some (x i)`) for $i \notin S$. -/
def mkRestriction {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (S : Finset ι) (x : Hypergrid m) : Restriction m :=
  fun i ↦ if i ∈ S then none else some (x i)

lemma mkRestriction_def {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (S : Finset ι) (x : Hypergrid m) :
    mkRestriction S x = fun i ↦ if i ∈ S then none else some (x i) := by rfl

@[simp, grind =]
lemma mkRestriction_apply {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (S : Finset ι) (x : Hypergrid m) (i : ι) :
    mkRestriction S x i = if i ∈ S then none else some (x i) := by rfl

@[simp, grind =]
lemma stars_mkRestriction {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (S : Finset ι) (x : Hypergrid m) :
    stars (mkRestriction S x) = S := by
  ext i
  simp [mkRestriction]

/-- Constructing a restriction from a complement assignment
$z \in \prod_{i \in S^c} \mathbb{Z}_{m_i}$ (`main.tex:1323`). -/
def restrictionOfCompl {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (S : Finset ι) (z : Hypergrid (fun i : (Sᶜ : Finset ι) ↦ m i.1)) : Restriction m :=
  fun i ↦ if h : i ∈ S then none else some (z ⟨i, Finset.mem_compl.mpr h⟩)

lemma restrictionOfCompl_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (S : Finset ι) (z : Hypergrid (fun i : (Sᶜ : Finset ι) ↦ m i.1)) :
    restrictionOfCompl S z =
      fun i ↦ if h : i ∈ S then none else some (z ⟨i, Finset.mem_compl.mpr h⟩) := by rfl

@[simp, grind =]
lemma stars_restrictionOfCompl {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (S : Finset ι) (z : Hypergrid (fun i : (Sᶜ : Finset ι) ↦ m i.1)) :
    stars (restrictionOfCompl S z) = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [restrictionOfCompl, hi]

lemma restrictionOfCompl_proj {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (S : Finset ι) (x : Hypergrid m) :
    restrictionOfCompl S (fun i : (Sᶜ : Finset ι) ↦ x i.1) = mkRestriction S x := by
  ext i
  by_cases hi : i ∈ S <;> simp [restrictionOfCompl, mkRestriction, hi]

/-- Merging a subgrid assignment $v \in \prod_{i \in \mathrm{stars}(\rho)} \mathbb{Z}_{m_i}$ with
the fixed coordinates of $\rho$ to obtain a full hypergrid point in $\mathbb{Z}_M$. -/
def extendRestriction {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (ρ : Restriction m) (v : Hypergrid (fun i : stars ρ ↦ m i.1)) : Hypergrid m :=
  fun i ↦ if h : i ∈ stars ρ then v ⟨i, h⟩ else (ρ i).getD 0

lemma extendRestriction_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (ρ : Restriction m) (v : Hypergrid (fun i : stars ρ ↦ m i.1)) :
    extendRestriction ρ v = fun i ↦ if h : i ∈ stars ρ then v ⟨i, h⟩ else (ρ i).getD 0 := by rfl

@[simp, grind =]
lemma extendRestriction_mem_stars {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (ρ : Restriction m) (v : Hypergrid (fun i : stars ρ ↦ m i.1)) (i : stars ρ) :
    extendRestriction ρ v i.1 = v i := by
  simp [extendRestriction, i.2]

lemma extendRestriction_eq_some {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (ρ : Restriction m) (v : Hypergrid (fun i : stars ρ ↦ m i.1)) {i : ι} {a : ZMod (m i)}
    (h : ρ i = some a) :
    extendRestriction ρ v i = a := by
  have hi : i ∉ stars ρ := by rw [mem_stars_iff, h]; simp
  simp [extendRestriction, hi, h]

/-- Predicate that $x \in \mathbb{Z}_M$ lies in the subgrid specified by $\rho$, i.e. $x_i = a$
whenever $\rho_i = \mathrm{some}\,a$. -/
def MatchesRestriction {ι : Type*} {m : ι → ℕ} (ρ : Restriction m) (x : Hypergrid m) : Prop :=
  ∀ i : ι, ∀ a : ZMod (m i), ρ i = some a → x i = a

@[simp, grind =]
lemma matchesRestriction_iff {ι : Type*} {m : ι → ℕ} {ρ : Restriction m} {x : Hypergrid m} :
    MatchesRestriction ρ x ↔ ∀ i a, ρ i = some a → x i = a := by rfl

lemma matchesRestriction_extendRestriction {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (ρ : Restriction m) (v : Hypergrid (fun i : stars ρ ↦ m i.1)) :
    MatchesRestriction ρ (extendRestriction ρ v) :=
  fun _ _ h ↦ extendRestriction_eq_some ρ v h

lemma extendRestriction_proj {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    {ρ : Restriction m} {x : Hypergrid m} (hx : MatchesRestriction ρ x) :
    extendRestriction ρ (fun i : stars ρ ↦ x i.1) = x := by
  ext i
  cases h : ρ i with
  | none =>
    have hi : i ∈ stars ρ := (mem_stars_iff ρ i).mpr h
    simp [extendRestriction, hi]
  | some a =>
    rw [extendRestriction_eq_some ρ _ h, hx i a h]

lemma extendRestriction_injective {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (ρ : Restriction m) :
    Function.Injective (extendRestriction ρ) := by
  intro u v huv
  ext i
  have h := congrFun huv i.1
  rwa [extendRestriction_mem_stars, extendRestriction_mem_stars] at h

/-- Total probability mass $\Pr_{x \sim p}[x \text{ matches } \rho]$ of the subgrid defined by
$\rho$. -/
noncomputable def subgridMass {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (ρ : Restriction m) : ℝ :=
  ∑ v : Hypergrid (fun i : stars ρ ↦ m i.1), p.toProbDist (extendRestriction ρ v)

lemma subgridMass_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (ρ : Restriction m) :
    subgridMass p ρ =
      ∑ v : Hypergrid (fun i : stars ρ ↦ m i.1), p.toProbDist (extendRestriction ρ v) := by rfl

lemma subgridMass_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (ρ : Restriction m) :
    0 ≤ subgridMass p ρ :=
  Finset.sum_nonneg fun _ _ ↦ p.toProbDist_nonneg _

lemma le_subgridMass_of_matches {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) {ρ : Restriction m} {x : Hypergrid m}
    (hx : MatchesRestriction ρ x) :
    p.toProbDist x ≤ subgridMass p ρ := by
  rw [← extendRestriction_proj hx, subgridMass]
  exact Finset.single_le_sum (fun v _ ↦ p.toProbDist_nonneg (extendRestriction ρ v))
    (mem_univ (fun i : stars ρ ↦ x i.1))

lemma subgridMass_pos_of_matches {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) {ρ : Restriction m} {x : Hypergrid m}
    (hx : MatchesRestriction ρ x) (hpos : 0 < p.toProbDist x) :
    0 < subgridMass p ρ :=
  lt_of_lt_of_le hpos (le_subgridMass_of_matches p hx)

/-- Subcube-conditioned distribution vector $p_{|\rho}$ over
$\prod_{i \in \mathrm{stars}(\rho)} \mathbb{Z}_{m_i}$ (defaulting to uniform when $\Pr_p[\rho] = 0$,
footnote 2 of `main.tex:119`). -/
noncomputable def condProbVec {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (ρ : Restriction m) :
    Hypergrid (fun i : stars ρ ↦ m i.1) → ℝ :=
  if subgridMass p ρ = 0 then
    (uniformPMF (Hypergrid (fun i : stars ρ ↦ m i.1))).toProbDist
  else
    fun v ↦ p.toProbDist (extendRestriction ρ v) / subgridMass p ρ

lemma isProbDist_condProbVec {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (ρ : Restriction m) :
    IsProbDist (condProbVec p ρ) := by
  dsimp only [condProbVec]
  split_ifs with h0
  · exact (uniformPMF _).isProbDist_toProbDist
  · have hpos : 0 < subgridMass p ρ :=
      lt_of_le_of_ne (subgridMass_nonneg p ρ) (Ne.symm h0)
    refine ⟨fun v ↦ div_nonneg (p.toProbDist_nonneg _) hpos.le, ?_⟩
    rw [← Finset.sum_div]
    exact div_self h0

/-- The subcube-conditioned `PMF` $p_{|\rho}$ on $\mathbb{Z}_{M_{\mathrm{stars}(\rho)}}$. -/
noncomputable def condPMF {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (ρ : Restriction m) :
    PMF (Hypergrid (fun i : stars ρ ↦ m i.1)) :=
  (isProbDist_condProbVec p ρ).toPMF

lemma toProbDist_condPMF_of_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) {ρ : Restriction m}
    (h0 : subgridMass p ρ = 0) :
    (condPMF p ρ).toProbDist = (uniformPMF (Hypergrid (fun i : stars ρ ↦ m i.1))).toProbDist := by
  rw [condPMF, IsProbDist.toProbDist_toPMF]
  simp only [condProbVec, h0, ↓reduceIte]

lemma condPMF_of_subgridMass_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) {ρ : Restriction m}
    (h0 : subgridMass p ρ = 0) :
    condPMF p ρ = uniformPMF (Hypergrid (fun i : stars ρ ↦ m i.1)) := by
  apply (probDistEquivPMF _).symm.injective
  apply Subtype.ext
  rw [probDistEquivPMF_symm_apply, probDistEquivPMF_symm_apply, toProbDist_condPMF_of_zero p h0]

lemma toProbDist_condPMF_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) {ρ : Restriction m}
    (hpos : 0 < subgridMass p ρ) (v : Hypergrid (fun i : stars ρ ↦ m i.1)) :
    (condPMF p ρ).toProbDist v =
      p.toProbDist (extendRestriction ρ v) / subgridMass p ρ := by
  rw [condPMF, IsProbDist.toProbDist_toPMF]
  simp [condProbVec, hpos.ne']

/-- Conditioning the uniform distribution on any restriction $\rho$ yields the uniform distribution
on the restricted hypergrid. -/
lemma condPMF_uniform {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (ρ : Restriction m) :
    condPMF (uniformPMF (Hypergrid m)) ρ =
      uniformPMF (Hypergrid (fun i : stars ρ ↦ m i.1)) := by
  apply (probDistEquivPMF _).symm.injective
  ext v
  simp only [probDistEquivPMF_symm_apply, condPMF, IsProbDist.toProbDist_toPMF, condProbVec]
  split_ifs with h0
  · rfl
  · dsimp only
    have hconst : ∀ w : Hypergrid (fun i : stars ρ ↦ m i.1),
        (uniformPMF (Hypergrid m)).toProbDist (extendRestriction ρ w) =
          (∏ i : ι, (m i : ℝ))⁻¹ :=
      fun w ↦ toProbDist_uniformPMF_hypergrid (extendRestriction ρ w)
    have hmass : subgridMass (uniformPMF (Hypergrid m)) ρ =
        (∏ i : stars ρ, (m i.1 : ℝ)) * (∏ i : ι, (m i : ℝ))⁻¹ := by
      simp only [subgridMass, hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [card_hypergrid (fun i : stars ρ ↦ m i.1), Nat.cast_prod]
    have hprod_ne : (∏ i : ι, (m i : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (NeZero.ne (m i))
    have hsub_ne : (∏ i : stars ρ, (m i.1 : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (NeZero.ne (m i.1))
    rw [hconst v, hmass, toProbDist_uniformPMF_hypergrid v]
    field_simp [hprod_ne, hsub_ne]

/-- Projecting the uniform distribution onto any coordinate subset yields the uniform
distribution. -/
lemma projPMF_uniform {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (S : Finset ι) :
    projPMF S (uniformPMF (Hypergrid m)) = uniformPMF (Hypergrid (fun i : S ↦ m i.1)) := by
  apply (probDistEquivPMF _).symm.injective
  ext u
  simp only [probDistEquivPMF_symm_apply]
  rw [toProbDist_projPMF S (uniformPMF (Hypergrid m)) u, toProbDist_uniformPMF_hypergrid u]
  have hcard : (univ.filter (fun x : Hypergrid m ↦ (fun i : S ↦ x i.1) = u)).card =
      ∏ i ∈ Sᶜ, m i := by
    let e : {x : Hypergrid m // (fun i : S ↦ x i.1) = u} ≃
        Hypergrid (fun i : (Sᶜ : Finset ι) ↦ m i.1) :=
      { toFun := fun x i ↦ x.1 i.1
        invFun := fun z ↦ ⟨fun i ↦ if hi : i ∈ S then u ⟨i, hi⟩ else
          z ⟨i, Finset.mem_compl.mpr hi⟩, by ext i; simp [i.2]⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          ext i; by_cases hi : i ∈ S
          · have hxi : u ⟨i, hi⟩ = x i := (congrFun hx ⟨i, hi⟩).symm
            simpa [hi] using hxi
          · simp [hi]
        right_inv := fun z ↦ by
          ext i; have hi : i.1 ∉ S := Finset.mem_compl.mp i.2; simp [hi] }
    calc (univ.filter (fun x : Hypergrid m ↦ (fun i : S ↦ x i.1) = u)).card
        = Fintype.card {x : Hypergrid m // (fun i : S ↦ x i.1) = u} :=
          (Fintype.card_of_subtype _ (fun _ ↦ Finset.mem_filter_univ _)).symm
      _ = Fintype.card (Hypergrid (fun i : (Sᶜ : Finset ι) ↦ m i.1)) :=
          Fintype.card_congr e
      _ = ∏ i : (Sᶜ : Finset ι), m i.1 := card_hypergrid _
      _ = ∏ i ∈ Sᶜ, m i := Finset.prod_coe_sort Sᶜ m
  have hsum : ∑ x ∈ univ.filter (fun x : Hypergrid m ↦ (fun i : S ↦ x i.1) = u),
      (uniformPMF (Hypergrid m)).toProbDist x =
        (∏ i ∈ Sᶜ, (m i : ℝ)) * (∏ i : ι, (m i : ℝ))⁻¹ := by
    simp_rw [toProbDist_uniformPMF_hypergrid]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_prod]
  rw [hsum]
  have hsplit : (∏ i : ι, (m i : ℝ)) = (∏ i ∈ S, (m i : ℝ)) * (∏ i ∈ Sᶜ, (m i : ℝ)) :=
    (Finset.prod_mul_prod_compl S (fun i ↦ (m i : ℝ))).symm
  have hSc_ne : (∏ i ∈ Sᶜ, (m i : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (NeZero.ne (m i))
  have hS_ne : (∏ i ∈ S, (m i : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (NeZero.ne (m i))
  have hcoe : (∏ i : S, (m i.1 : ℝ)) = ∏ i ∈ S, (m i : ℝ) :=
    Finset.prod_coe_sort S (fun i ↦ (m i : ℝ))
  rw [hcoe, hsplit]
  field_simp [hS_ne, hSc_ne]

end RestrictionsAndProjections

/-! ### 4. Random restrictions (`bernoulliSubsetPMF`, `randRestrictionPMF`, `seqRestrictionPMF`) -/

section RandomRestrictions

/-- Weight of a subset $S \subseteq \iota$ under the $\sigma$-Bernoulli subset distribution
$\mathcal{S}_\sigma$: $\sigma^{|S|} (1 - \sigma)^{|\iota \setminus S|}$. -/
def bernoulliSubsetWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ℝ) (S : Finset ι) : ℝ :=
  σ ^ S.card * (1 - σ) ^ Sᶜ.card

lemma isProbDist_bernoulliSubsetWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    IsProbDist (bernoulliSubsetWeight (ι := ι) σ) := by
  refine ⟨fun S ↦ mul_nonneg (pow_nonneg hσ0 _) (pow_nonneg (sub_nonneg.mpr hσ1) _), ?_⟩
  have hprod : ∏ _i : ι, (σ + (1 - σ)) = 1 := by simp
  rw [Finset.prod_add] at hprod
  rw [← hprod]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp [bernoulliSubsetWeight, Finset.prod_const, Finset.sdiff_eq_inter_compl]

/-- The $\sigma$-Bernoulli subset distribution $\mathcal{S}_\sigma$ on `Finset ι`
(`Definition 2`, `main.tex:184`). -/
noncomputable def bernoulliSubsetPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) : PMF (Finset ι) :=
  (isProbDist_bernoulliSubsetWeight (ι := ι) hσ0 hσ1).toPMF

lemma toProbDist_bernoulliSubsetPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (S : Finset ι) :
    (bernoulliSubsetPMF (ι := ι) σ hσ0 hσ1).toProbDist S =
      σ ^ S.card * (1 - σ) ^ Sᶜ.card := by
  rw [bernoulliSubsetPMF, IsProbDist.toProbDist_toPMF]
  rfl

@[simp]
lemma toReal_bernoulliSubsetPMF_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (S : Finset ι) :
    (bernoulliSubsetPMF (ι := ι) σ hσ0 hσ1 S).toReal =
      σ ^ S.card * (1 - σ) ^ Sᶜ.card :=
  toProbDist_bernoulliSubsetPMF hσ0 hσ1 S

/-- The random restriction distribution $\mathcal{D}_\sigma(p)$ obtained by drawing
$S \sim \mathcal{S}_\sigma$ and $x \sim p$ independently and returning $\rho(S, x)$
(`\label{eq:rr-intro}`, `main.tex:184-193`). -/
noncomputable def randRestrictionPMF {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (p : PMF (Hypergrid m)) : PMF (Restriction m) :=
  (bernoulliSubsetPMF σ hσ0 hσ1).bind fun S ↦ p.map (mkRestriction S)

lemma randRestrictionPMF_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (p : PMF (Hypergrid m)) :
    randRestrictionPMF σ hσ0 hσ1 p =
      (bernoulliSubsetPMF σ hσ0 hσ1).bind fun S ↦ p.map (mkRestriction S) := by rfl

/-- Probability weight of `uniformSubsetPMF`. -/
noncomputable def uniformSubsetWeight {ι : Type*} [Fintype ι]
    (t : ℕ) (S : Finset ι) : ℝ :=
  if S.card = t then ((Fintype.card ι).choose t : ℝ)⁻¹ else 0

lemma isProbDist_uniformSubsetWeight {ι : Type*} [Fintype ι]
    {t : ℕ} (ht : t ≤ Fintype.card ι) :
    IsProbDist (uniformSubsetWeight (ι := ι) t) := by
  classical
  refine ⟨fun S ↦ by dsimp [uniformSubsetWeight]; split_ifs <;> positivity, ?_⟩
  simp only [uniformSubsetWeight, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : univ.filter (fun S : Finset ι ↦ S.card = t) = univ.powersetCard t := by
    ext S; simp
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos ht).ne')

/-- Uniform distribution $\mathcal{S}(t)$ over all $t$-element subsets of $\iota$
(`main.tex:318`), guarded by $t \le |\iota|$. -/
noncomputable def uniformSubsetPMF {ι : Type*} [Fintype ι]
    (t : ℕ) (ht : t ≤ Fintype.card ι) : PMF (Finset ι) :=
  (isProbDist_uniformSubsetWeight ht).toPMF

lemma toProbDist_uniformSubsetPMF {ι : Type*} [Fintype ι]
    {t : ℕ} (ht : t ≤ Fintype.card ι) (S : Finset ι) :
    (uniformSubsetPMF t ht).toProbDist S =
      if S.card = t then ((Fintype.card ι).choose t : ℝ)⁻¹ else 0 := by
  rw [uniformSubsetPMF, IsProbDist.toProbDist_toPMF]
  rfl

/-- Fixed-size random restriction distribution $\mathcal{D}(t, p)$ obtained by sampling
$S \sim \mathcal{S}(t)$ and $y \sim p$ independently (`main.tex:318-320`). -/
noncomputable def fixedSizeRestrictionPMF {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (t : ℕ) (ht : t ≤ Fintype.card ι) (p : PMF (Hypergrid m)) : PMF (Restriction m) :=
  (uniformSubsetPMF t ht).bind fun S ↦ p.map (mkRestriction S)

lemma fixedSizeRestrictionPMF_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (t : ℕ) (ht : t ≤ Fintype.card ι) (p : PMF (Hypergrid m)) :
    fixedSizeRestrictionPMF t ht p =
      (uniformSubsetPMF t ht).bind fun S ↦ p.map (mkRestriction S) := by rfl

/-- Decomposition of $\mathcal{S}_\sigma$ by subset size $k \sim \mathrm{Bin}(|\iota|, \sigma)$
(`main.tex:1552`). -/
lemma expectPMF_bernoulliSubsetPMF_eq_sum_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (f : Finset ι → ℝ) :
    expectPMF (bernoulliSubsetPMF σ hσ0 hσ1) f =
      ∑ k : Fin (Fintype.card ι + 1),
        ((Fintype.card ι).choose k.1 : ℝ) * σ ^ k.1 * (1 - σ) ^ (Fintype.card ι - k.1) *
          expectPMF (uniformSubsetPMF k.1 (Nat.le_of_lt_succ k.2)) f := by
  rw [expectPMF_def]
  have hpart : ∑ S : Finset ι, (bernoulliSubsetPMF σ hσ0 hσ1).toProbDist S * f S =
      ∑ k : Fin (Fintype.card ι + 1),
        ∑ S ∈ univ.powersetCard k.1, (bernoulliSubsetPMF σ hσ0 hσ1).toProbDist S * f S := by
    have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin (Fintype.card ι + 1))))
        (fun k : Fin (Fintype.card ι + 1) ↦ (univ.powersetCard k.1 : Finset (Finset ι))) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro S hSi hSj
      exact hij (Fin.ext ((Finset.mem_powersetCard_univ.mp hSi).symm.trans
        (Finset.mem_powersetCard_univ.mp hSj)))
    have hbiU : (univ : Finset (Fin (Fintype.card ι + 1))).biUnion
        (fun k ↦ (univ : Finset ι).powersetCard k.1) = univ := by
      ext S
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_powersetCard_univ, true_and,
        iff_true]
      exact ⟨⟨S.card, Nat.lt_succ_of_le S.card_le_univ⟩, rfl⟩
    rw [← Finset.sum_biUnion hdisj, hbiU]
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.1 ≤ Fintype.card ι := Nat.le_of_lt_succ k.2
  have hchoose_ne : ((Fintype.card ι).choose k.1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  rw [expectPMF_def]
  have hsub : ∑ S : Finset ι, (uniformSubsetPMF k.1 hk).toProbDist S * f S =
      ((Fintype.card ι).choose k.1 : ℝ)⁻¹ * ∑ S ∈ univ.powersetCard k.1, f S := by
    simp_rw [toProbDist_uniformSubsetPMF hk, ite_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S; simp
  rw [hsub]
  have hlhs : ∑ S ∈ univ.powersetCard k.1, (bernoulliSubsetPMF σ hσ0 hσ1).toProbDist S * f S =
      σ ^ k.1 * (1 - σ) ^ (Fintype.card ι - k.1) * ∑ S ∈ univ.powersetCard k.1, f S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hcard : S.card = k.1 := Finset.mem_powersetCard_univ.mp hS
    have hcompl : Sᶜ.card = Fintype.card ι - k.1 := by
      rw [Finset.card_compl, hcard]
    rw [toProbDist_bernoulliSubsetPMF hσ0 hσ1 S, hcard, hcompl, mul_assoc]
  rw [hlhs]
  field_simp [hchoose_ne]

/-- Expectation decomposition of $\mathcal{D}_\sigma(p)$ into $\mathcal{D}(k, p)$ weighted by
binomial probabilities (`main.tex:1552`). -/
lemma expectPMF_randRestrictionPMF_eq_sum_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (p : PMF (Hypergrid m)) (f : Restriction m → ℝ) :
    expectPMF (randRestrictionPMF σ hσ0 hσ1 p) f =
      ∑ k : Fin (Fintype.card ι + 1),
        ((Fintype.card ι).choose k.1 : ℝ) * σ ^ k.1 * (1 - σ) ^ (Fintype.card ι - k.1) *
          expectPMF (fixedSizeRestrictionPMF k.1 (Nat.le_of_lt_succ k.2) p) f := by
  rw [randRestrictionPMF, expectPMF_bind,
    expectPMF_bernoulliSubsetPMF_eq_sum_card hσ0 hσ1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fixedSizeRestrictionPMF, expectPMF_bind]

/-- An ordered sequence $\pi : \mathrm{Fin}\,k \hookrightarrow \iota$ of $k$ distinct coordinates
from $\iota$ (`main.tex:1027`). -/
abbrev CoordSeq (k : ℕ) (ι : Type*) : Type _ :=
  Fin k ↪ ι

/-- Finite set $S(\pi) = \{\pi(1), \ldots, \pi(k)\}$ of coordinates in an ordered sequence $\pi$. -/
def seqSet {k : ℕ} {ι : Type*} (π : CoordSeq k ι) : Finset ι :=
  univ.map π

lemma seqSet_def {k : ℕ} {ι : Type*} (π : CoordSeq k ι) :
    seqSet π = univ.map π := by rfl

@[simp, grind =]
lemma card_seqSet {k : ℕ} {ι : Type*} (π : CoordSeq k ι) :
    (seqSet π).card = k := by
  simp [seqSet]

@[simp, grind =]
lemma mem_seqSet_iff {k : ℕ} {ι : Type*} (π : CoordSeq k ι) (j : ι) :
    j ∈ seqSet π ↔ ∃ i : Fin k, π i = j := by
  simp [seqSet]

/-- Restriction $\rho(\pi, y)$ induced by an ordered sequence $\pi$ and $y \in \mathbb{Z}_M$
(`Definition 12`, `main.tex:1028-1034`). -/
def seqRestriction {k : ℕ} {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (π : CoordSeq k ι) (y : Hypergrid m) : Restriction m :=
  mkRestriction (seqSet π) y

lemma seqRestriction_def {k : ℕ} {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (π : CoordSeq k ι) (y : Hypergrid m) :
    seqRestriction π y = mkRestriction (seqSet π) y := by rfl

@[simp]
lemma stars_seqRestriction {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (π : CoordSeq k ι) (y : Hypergrid m) :
    stars (seqRestriction π y) = seqSet π :=
  stars_mkRestriction (seqSet π) y

/-- Removing the $i$-th entry of a $(t+1)$-sequence $\pi$ to obtain the $t$-sequence $\pi_{-i}$
(`main.tex:1056`). -/
def punctureSeq {t : ℕ} {ι : Type*} (π : CoordSeq (t + 1) ι) (i : Fin (t + 1)) :
    CoordSeq t ι :=
  (Fin.succAboveEmb i).trans π

lemma punctureSeq_def {t : ℕ} {ι : Type*} (π : CoordSeq (t + 1) ι) (i : Fin (t + 1)) :
    punctureSeq π i = (Fin.succAboveEmb i).trans π := by rfl

@[simp, grind =]
lemma punctureSeq_apply {t : ℕ} {ι : Type*} (π : CoordSeq (t + 1) ι) (i : Fin (t + 1))
    (j : Fin t) :
    punctureSeq π i j = π (i.succAbove j) := by rfl

@[simp]
lemma seqSet_punctureSeq {t : ℕ} {ι : Type*} [DecidableEq ι]
    (π : CoordSeq (t + 1) ι) (i : Fin (t + 1)) :
    seqSet (punctureSeq π i) = (seqSet π).erase (π i) := by
  ext x
  simp only [mem_seqSet_iff, Finset.mem_erase, punctureSeq_apply]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨π.injective.ne (Fin.succAbove_ne i j), i.succAbove j, rfl⟩
  · rintro ⟨hne, k, rfl⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (fun h ↦ hne (congrArg π h))
    exact ⟨j, rfl⟩

lemma card_coordSeq {ι : Type*} [Fintype ι] (k : ℕ) :
    Fintype.card (CoordSeq k ι) = (Fintype.card ι).descFactorial k := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin]

lemma nonempty_coordSeq {ι : Type*} [Fintype ι] {k : ℕ} (hk : k ≤ Fintype.card ι) :
    Nonempty (CoordSeq k ι) := by
  rw [← Fintype.card_pos_iff, card_coordSeq]
  exact Nat.descFactorial_pos.mpr hk

/-- Uniform distribution over ordered $k$-sequences `CoordSeq k ι`. -/
noncomputable def uniformSeqPMF {ι : Type*} [Fintype ι] (k : ℕ) (hk : k ≤ Fintype.card ι) :
    PMF (CoordSeq k ι) :=
  have _ := nonempty_coordSeq hk
  uniformPMF (CoordSeq k ι)

lemma toProbDist_uniformSeqPMF {ι : Type*} [Fintype ι] {k : ℕ} (hk : k ≤ Fintype.card ι)
    (π : CoordSeq k ι) :
    (uniformSeqPMF k hk).toProbDist π = ((Fintype.card ι).descFactorial k : ℝ)⁻¹ := by
  have _ := nonempty_coordSeq hk
  rw [uniformSeqPMF, toProbDist_uniformPMF, card_coordSeq]

/-- Ordered-sequence restriction distribution $\mathcal{D}'(k, p)$ on `CoordSeq k ι × Hypergrid m`
(`main.tex:1039-1055`). -/
noncomputable def seqRestrictionPMF {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (k : ℕ) (hk : k ≤ Fintype.card ι) (p : PMF (Hypergrid m)) :
    PMF (CoordSeq k ι × Hypergrid m) :=
  (uniformSeqPMF k hk).bind fun π ↦ p.map fun y ↦ (π, y)

lemma seqRestrictionPMF_def {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (k : ℕ) (hk : k ≤ Fintype.card ι) (p : PMF (Hypergrid m)) :
    seqRestrictionPMF k hk p = (uniformSeqPMF k hk).bind fun π ↦ p.map fun y ↦ (π, y) := by rfl

/-- Mapping a uniformly random $k$-sequence $\pi$ to its underlying set $S(\pi)$ yields the
uniform $k$-subset distribution $\mathcal{S}(k)$ (`main.tex:1042`). -/
lemma map_seqSet_uniformSeqPMF {ι : Type*} [Fintype ι]
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (uniformSeqPMF k hk).map seqSet = uniformSubsetPMF k hk := by
  classical
  have _ := nonempty_coordSeq hk
  apply (probDistEquivPMF _).symm.injective
  ext S
  simp only [probDistEquivPMF_symm_apply]
  rw [toProbDist_map, toProbDist_uniformSubsetPMF hk S]
  simp_rw [uniformSeqPMF, toProbDist_uniformPMF, card_coordSeq]
  rw [Finset.sum_const, nsmul_eq_mul]
  split_ifs with hScard
  · have hfiber : (univ.filter (fun π : CoordSeq k ι ↦ seqSet π = S)).card = k.factorial := by
      let e : {π : CoordSeq k ι // seqSet π = S} ≃ (Fin k ≃ S) :=
        { toFun := fun ⟨π, hπ⟩ ↦ Equiv.ofBijective
            (fun j ↦ ⟨π j, hπ ▸ (mem_seqSet_iff π (π j)).mpr ⟨j, rfl⟩⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun a b hab ↦ π.injective (congrArg Subtype.val hab), by simp [hScard]⟩)
          invFun := fun σ ↦ ⟨σ.toEmbedding.trans (Function.Embedding.subtype _), by
            ext x; simp only [mem_seqSet_iff, Function.Embedding.trans_apply,
              Function.Embedding.coe_subtype, Equiv.coe_toEmbedding]
            exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (σ j).2, fun hx ↦ ⟨σ.symm ⟨x, hx⟩, by simp⟩⟩⟩
          left_inv := fun ⟨π, _⟩ ↦ by ext j; rfl
          right_inv := fun σ ↦ by ext j; rfl }
      have hcardS : Fintype.card S = k := by rw [Fintype.card_coe, hScard]
      have hcongr : (Fin k ≃ S) ≃ Equiv.Perm (Fin k) :=
        Equiv.equivCongr (Equiv.refl (Fin k)) (Fintype.equivFinOfCardEq hcardS)
      rw [← Fintype.card_of_subtype _ (fun _ ↦ Finset.mem_filter_univ _), Fintype.card_congr e,
        Fintype.card_congr hcongr, Fintype.card_perm, Fintype.card_fin]
    rw [hfiber, Nat.descFactorial_eq_factorial_mul_choose]
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hch_ne : ((Fintype.card ι).choose k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
    push_cast
    field_simp [hfac_ne, hch_ne]
  · have hempty : univ.filter (fun π : CoordSeq k ι ↦ seqSet π = S) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro π _ hπ
      exact hScard (hπ ▸ card_seqSet π)
    simp [hempty]

/-- Sampling $(\pi, y) \sim \mathcal{D}'(k, p)$ and returning $\rho(\pi, y)$ has the exact law
$\mathcal{D}(k, p)$ (`main.tex:1046`). -/
lemma map_seqRestriction_eq_fixedSizeRestrictionPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} {k : ℕ} (hk : k ≤ Fintype.card ι) (p : PMF (Hypergrid m)) :
    (seqRestrictionPMF k hk p).map (fun q ↦ seqRestriction q.1 q.2) =
      fixedSizeRestrictionPMF k hk p := by
  rw [seqRestrictionPMF, fixedSizeRestrictionPMF, ← map_seqSet_uniformSeqPMF hk]
  simp [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, seqRestriction]

/-- Puncturing a uniformly random $(t+1)$-sequence $\pi$ at a fixed index
$i \in \mathrm{Fin}\,(t+1)$ yields a uniformly random $t$-sequence (`main.tex:1057-1063`). -/
lemma map_punctureSeq_uniformSeqPMF {ι : Type*} [Fintype ι]
    {t : ℕ} (ht : t + 1 ≤ Fintype.card ι) (i : Fin (t + 1)) :
    (uniformSeqPMF (t + 1) ht).map (fun π ↦ punctureSeq π i) =
      uniformSeqPMF t (Nat.le_of_succ_le ht) := by
  classical
  have _ := nonempty_coordSeq ht
  have _ := nonempty_coordSeq (Nat.le_of_succ_le ht)
  apply (probDistEquivPMF _).symm.injective
  ext τ
  simp only [probDistEquivPMF_symm_apply]
  rw [toProbDist_map]
  simp_rw [uniformSeqPMF, toProbDist_uniformPMF, card_coordSeq]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hfiber : (univ.filter (fun π : CoordSeq (t + 1) ι ↦ punctureSeq π i = τ)).card =
      Fintype.card ι - t := by
    let complSet : Finset ι := (seqSet τ)ᶜ
    let ins : complSet → Fin (t + 1) → ι := fun a ↦ @Fin.insertNth t (fun _ ↦ ι) i a.1 τ
    let e : {π : CoordSeq (t + 1) ι // punctureSeq π i = τ} ≃ complSet :=
      { toFun := fun ⟨π, hπ⟩ ↦ ⟨π i, by
          rw [Finset.mem_compl, mem_seqSet_iff]
          rintro ⟨j, hj⟩
          have h1 : π (i.succAbove j) = π i := by
            rw [← punctureSeq_apply, hπ, hj]
          exact Fin.succAbove_ne i j (π.injective h1)⟩
        invFun := fun a ↦ ⟨⟨ins a, by
          intro x y hxy
          by_cases hxi : x = i <;> by_cases hyi : y = i
          · rw [hxi, hyi]
          · exfalso
            obtain ⟨jy, rfl⟩ := Fin.exists_succAbove_eq hyi
            subst hxi
            simp only [ins, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hxy
            exact (Finset.mem_compl.mp a.2) ((mem_seqSet_iff τ a.1).mpr ⟨jy, hxy.symm⟩)
          · exfalso
            obtain ⟨jx, rfl⟩ := Fin.exists_succAbove_eq hxi
            subst hyi
            simp only [ins, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hxy
            exact (Finset.mem_compl.mp a.2) ((mem_seqSet_iff τ a.1).mpr ⟨jx, hxy⟩)
          · obtain ⟨jx, rfl⟩ := Fin.exists_succAbove_eq hxi
            obtain ⟨jy, rfl⟩ := Fin.exists_succAbove_eq hyi
            simp only [ins, Fin.insertNth_apply_succAbove] at hxy
            rw [τ.injective hxy]⟩, by
          ext j
          exact @Fin.insertNth_apply_succAbove t (fun _ ↦ ι) i a.1 τ j⟩
        left_inv := fun ⟨π, hπ⟩ ↦ by
          ext x
          by_cases hxi : x = i
          · subst hxi
            exact @Fin.insertNth_apply_same t (fun _ ↦ ι) x (π x) τ
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxi
            change @Fin.insertNth t (fun _ ↦ ι) i (π i) τ (i.succAbove j) = π (i.succAbove j)
            rw [Fin.insertNth_apply_succAbove, ← hπ, punctureSeq_apply]
        right_inv := fun a ↦ by
          ext
          exact @Fin.insertNth_apply_same t (fun _ ↦ ι) i a.1 τ }
    rw [← Fintype.card_of_subtype _ (fun _ ↦ Finset.mem_filter_univ _), Fintype.card_congr e,
      Fintype.card_coe, Finset.card_compl, card_seqSet]
  rw [hfiber, Nat.descFactorial_succ]
  have hsub_ne : ((Fintype.card ι - t : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have hdesc_ne : ((Fintype.card ι).descFactorial t : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (Nat.le_of_succ_le ht)).ne'
  push_cast
  field_simp [hsub_ne, hdesc_ne]

/-- Marginalizing $(\pi, y) \sim \mathcal{D}'(t+1, p)$ to $(\pi_{-i}, y)$ yields
$\mathcal{D}'(t, p)$ (`main.tex:1057-1063`). -/
lemma map_punctureSeq_seqRestrictionPMF {ι : Type*} [Fintype ι] {m : ι → ℕ}
    {t : ℕ} (ht : t + 1 ≤ Fintype.card ι) (p : PMF (Hypergrid m)) (i : Fin (t + 1)) :
    (seqRestrictionPMF (t + 1) ht p).map (fun q ↦ (punctureSeq q.1 i, q.2)) =
      seqRestrictionPMF t (Nat.le_of_succ_le ht) p := by
  rw [seqRestrictionPMF, seqRestrictionPMF, ← map_punctureSeq_uniformSeqPMF ht i]
  simp [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]

end RandomRestrictions

/-! ### 5. Coordinate bias $\mu_i^{c,d}(p)$ and $\ell_2$ bias norm $\|\mu(p)\|_2$ -/

section BiasVector

/-- Marginal coordinate probability $\Pr_{x \sim p}[x_i = a]$ for $i \in \iota$ and
$a \in \mathbb{Z}_{m_i}$. -/
noncomputable def coordMarginal {ι : Type*} {m : ι → ℕ}
    (p : PMF (Hypergrid m)) (i : ι) (a : ZMod (m i)) : ℝ :=
  (p.map (fun x : Hypergrid m ↦ x i)).toProbDist a

lemma coordMarginal_def {ι : Type*} {m : ι → ℕ}
    (p : PMF (Hypergrid m)) (i : ι) (a : ZMod (m i)) :
    coordMarginal p i a = (p.map (fun x : Hypergrid m ↦ x i)).toProbDist a := by rfl

lemma coordMarginal_eq_sum_filter {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (i : ι) (a : ZMod (m i)) :
    coordMarginal p i a =
      ∑ x ∈ univ.filter (fun x : Hypergrid m ↦ x i = a), p.toProbDist x := by
  rw [coordMarginal_def]
  exact toProbDist_map p (fun x : Hypergrid m ↦ x i) a

lemma coordMarginal_nonneg {ι : Type*} {m : ι → ℕ}
    (p : PMF (Hypergrid m)) (i : ι) (a : ZMod (m i)) :
    0 ≤ coordMarginal p i a := by
  rw [coordMarginal_def]
  exact (p.map (fun x : Hypergrid m ↦ x i)).toProbDist_nonneg a

lemma sum_coordMarginal {ι : Type*} {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (i : ι) :
    ∑ a : ZMod (m i), coordMarginal p i a = 1 := by
  simp_rw [coordMarginal_def]
  exact (p.map (fun x : Hypergrid m ↦ x i)).isProbDist_toProbDist.sum_eq_one

/-- Pairwise coordinate bias $\mu_i^{c,d}(p) = (\Pr[x_i = c] - \Pr[x_i = d]) /
(\Pr[x_i = c] + \Pr[x_i = d])$, defaulting to $0$ when both probabilities are $0$
(`Definition 3 / \label{mu-c_definition}`, `main.tex:197-203`). -/
noncomputable def coordBias {ι : Type*} {m : ι → ℕ}
    (p : PMF (Hypergrid m)) (i : ι) (c d : ZMod (m i)) : ℝ :=
  (coordMarginal p i c - coordMarginal p i d) /
    (coordMarginal p i c + coordMarginal p i d)

lemma coordBias_def {ι : Type*} {m : ι → ℕ}
    (p : PMF (Hypergrid m)) (i : ι) (c d : ZMod (m i)) :
    coordBias p i c d =
      (coordMarginal p i c - coordMarginal p i d) /
        (coordMarginal p i c + coordMarginal p i d) := by rfl

@[simp, grind =]
lemma coordBias_self {ι : Type*} {m : ι → ℕ}
    (p : PMF (Hypergrid m)) (i : ι) (c : ZMod (m i)) :
    coordBias p i c c = 0 := by
  simp [coordBias]

lemma coordBias_swap {ι : Type*} {m : ι → ℕ}
    (p : PMF (Hypergrid m)) (i : ι) (c d : ZMod (m i)) :
    coordBias p i d c = -coordBias p i c d := by
  simp only [coordBias]
  rw [add_comm (coordMarginal p i d)]
  ring

lemma abs_coordBias_le_one {ι : Type*} {m : ι → ℕ}
    (p : PMF (Hypergrid m)) (i : ι) (c d : ZMod (m i)) :
    |coordBias p i c d| ≤ 1 := by
  rw [coordBias_def, abs_div]
  have hc := coordMarginal_nonneg p i c
  have hd := coordMarginal_nonneg p i d
  rw [abs_of_nonneg (add_nonneg hc hd)]
  rcases (add_nonneg hc hd).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · rw [div_le_one hpos]
    rcases le_total (coordMarginal p i c) (coordMarginal p i d) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith

/-- Squared $\ell_2$ norm of the bias vector:
$\|\mu(p)\|_2^2 = \sum_{i \in \iota} \sum_{c, d \in \mathbb{Z}_{m_i}} (\mu_i^{c,d}(p))^2$
(`Definition 3 / \label{mu-c_definition}`, `main.tex:204-209`). -/
noncomputable def biasNormSq {ι : Type*} [Fintype ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) : ℝ :=
  ∑ i : ι, ∑ c : ZMod (m i), ∑ d : ZMod (m i), (coordBias p i c d) ^ 2

lemma biasNormSq_def {ι : Type*} [Fintype ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) :
    biasNormSq p = ∑ i : ι, ∑ c : ZMod (m i), ∑ d : ZMod (m i), (coordBias p i c d) ^ 2 := by rfl

/-- Euclidean $\ell_2$ norm $\|\mu(p)\|_2 = \sqrt{\|\mu(p)\|_2^2}$ of the bias vector
(`Definition 3 / \label{mu-c_definition}`, `main.tex:206`). -/
noncomputable def biasNorm {ι : Type*} [Fintype ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) : ℝ :=
  √(biasNormSq p)

lemma biasNorm_def {ι : Type*} [Fintype ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) :
    biasNorm p = √(biasNormSq p) := by rfl

lemma biasNormSq_nonneg {ι : Type*} [Fintype ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) :
    0 ≤ biasNormSq p :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma biasNorm_nonneg {ι : Type*} [Fintype ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) :
    0 ≤ biasNorm p :=
  Real.sqrt_nonneg _

@[simp]
lemma sq_biasNorm {ι : Type*} [Fintype ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) :
    (biasNorm p) ^ 2 = biasNormSq p :=
  Real.sq_sqrt (biasNormSq_nonneg p)

lemma biasNorm_le_mul_sqrt {ι : Type*} [Fintype ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) :
    biasNorm p ≤ (maxSide m : ℝ) * √(Fintype.card ι : ℝ) := by
  have hsq : biasNormSq p ≤ (maxSide m : ℝ) ^ 2 * (Fintype.card ι : ℝ) := by
    calc biasNormSq p
        ≤ ∑ i : ι, (m i : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc ∑ c : ZMod (m i), ∑ d : ZMod (m i), (coordBias p i c d) ^ 2
              ≤ ∑ _c : ZMod (m i), ∑ _d : ZMod (m i), (1 : ℝ) :=
                Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦ by
                  have h1 := abs_coordBias_le_one p i c d
                  nlinarith [abs_nonneg (coordBias p i c d), sq_abs (coordBias p i c d)]
            _ = (m i : ℝ) ^ 2 := by simp [ZMod.card, sq]
      _ ≤ ∑ _i : ι, (maxSide m : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _)
            (Nat.cast_le.mpr (le_maxSide m i)) 2
      _ = (maxSide m : ℝ) ^ 2 * (Fintype.card ι : ℝ) := by
          simp [mul_comm]
  calc biasNorm p = √(biasNormSq p) := by rw [biasNorm_def]
    _ ≤ √((maxSide m : ℝ) ^ 2 * (Fintype.card ι : ℝ)) := Real.sqrt_le_sqrt hsq
    _ = (maxSide m : ℝ) * √(Fintype.card ι : ℝ) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Under the uniform distribution on `Hypergrid m`, every coordinate marginal equals $1/m_i$. -/
lemma coordMarginal_uniform {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (i : ι) (a : ZMod (m i)) :
    coordMarginal (uniformPMF (Hypergrid m)) i a = (m i : ℝ)⁻¹ := by
  let u : Hypergrid (fun j : ({i} : Finset ι) ↦ m j.1) :=
    fun j ↦ cast (congrArg (fun k ↦ ZMod (m k)) (Finset.mem_singleton.mp j.2).symm) a
  have hproj := congrArg (fun q ↦ q.toProbDist u) (projPMF_uniform (m := m) {i})
  rw [toProbDist_projPMF {i} (uniformPMF (Hypergrid m)) u,
    toProbDist_uniformPMF_hypergrid u] at hproj
  have hprod : (∏ j : ({i} : Finset ι), (m j.1 : ℝ)) = (m i : ℝ) := by
    rw [Finset.prod_coe_sort ({i} : Finset ι) (fun k ↦ (m k : ℝ)), Finset.prod_singleton]
  rw [hprod] at hproj
  rw [← hproj, coordMarginal_eq_sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    funext ⟨j, hj⟩
    have hji : j = i := Finset.mem_singleton.mp hj
    subst hji
    exact hx
  · intro hx
    exact congrFun hx ⟨i, Finset.mem_singleton_self i⟩

@[simp]
lemma coordBias_uniform {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (i : ι) (c d : ZMod (m i)) :
    coordBias (uniformPMF (Hypergrid m)) i c d = 0 := by
  simp [coordBias, coordMarginal_uniform]

@[simp]
lemma biasNormSq_uniform {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] :
    biasNormSq (uniformPMF (Hypergrid m)) = 0 := by
  simp [biasNormSq]

@[simp]
lemma biasNorm_uniform {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] :
    biasNorm (uniformPMF (Hypergrid m)) = 0 := by
  simp [biasNorm]

/-- Bias vector $\ell_2$ norm of the subcube-conditioned distribution $p_{|\rho}$. -/
noncomputable def restrictedBiasNorm {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (ρ : Restriction m) : ℝ :=
  biasNorm (condPMF p ρ)

lemma restrictedBiasNorm_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (ρ : Restriction m) :
    restrictedBiasNorm p ρ = biasNorm (condPMF p ρ) := by rfl

end BiasVector

end Papers.arxiv_2302_09013
