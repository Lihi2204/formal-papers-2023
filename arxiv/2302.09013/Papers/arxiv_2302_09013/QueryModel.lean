module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Cassandra Marcussen, "Uniformity
   Testing over Hypergrids with Subcube Conditioning", arXiv:2302.09013 (v2),
   https://arxiv.org/abs/2302.09013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2302_09013.Hypergrid

/-!
# Hypergrid Hamming Graph, Sample-Access Algorithms, and Subcube Query Trees

Shared graph and query-complexity carriers for Xi Chen and Cassandra Marcussen,
*"Uniformity Testing over Hypergrids with Subcube Conditioning"* (`arXiv:2302.09013v2`),
Sections 1, 2, 3, 4.1, and 5:

- **Hypergrid Hamming graph**: `hypergridGraph m : SimpleGraph (Hypergrid m)` ($\mathcal{H}$,
  `main.tex:542-544, 792`), paired with `Digraph.IsOrientationOf` and `Digraph.outDegree` from
  `PaperLib.Combinatorics.Digraph.Basic`.
- **Finite i.i.d. product law**: `iidPMF N p` on `Fin N → α`.
- **Randomized sample-access algorithms**: `SampleAlg α`, `sampleCost`, `eval`, `acceptProb`,
  `rejectProb`, batch sampling `ofBatch`, per-sample randomized simulation `pullback`, and
  information-theoretic sample-complexity TV bound `abs_acceptProb_sub_le_tvDist_iidPMF`.
- **Randomized subcube-conditioning query algorithms**: `SubcubeAlg m`, `queryCost`, `eval`,
  `acceptProb`, `rejectProb`, subcube sample simulation `ofSampleAlg`, restriction composition
  `composeRestriction`, recursive restriction simulation `restrictTo`, and random-restriction
  sampling `sampleRandRestriction`.

## Main declarations

- `Papers.arxiv_2302_09013.hypergridGraph`
- `Papers.arxiv_2302_09013.iidPMF`
- `Papers.arxiv_2302_09013.SampleAlg`, `Papers.arxiv_2302_09013.SampleAlg.sampleCost`,
  `Papers.arxiv_2302_09013.SampleAlg.eval`, `Papers.arxiv_2302_09013.SampleAlg.acceptProb`,
  `Papers.arxiv_2302_09013.SampleAlg.rejectProb`, `Papers.arxiv_2302_09013.SampleAlg.ofBatch`,
  `Papers.arxiv_2302_09013.SampleAlg.pullback`,
  `Papers.arxiv_2302_09013.SampleAlg.abs_acceptProb_sub_le_tvDist_iidPMF`
- `Papers.arxiv_2302_09013.SubcubeAlg`, `Papers.arxiv_2302_09013.SubcubeAlg.queryCost`,
  `Papers.arxiv_2302_09013.SubcubeAlg.eval`, `Papers.arxiv_2302_09013.SubcubeAlg.acceptProb`,
  `Papers.arxiv_2302_09013.SubcubeAlg.rejectProb`,
  `Papers.arxiv_2302_09013.SubcubeAlg.ofSampleAlg`,
  `Papers.arxiv_2302_09013.composeRestriction`,
  `Papers.arxiv_2302_09013.SubcubeAlg.restrictTo`,
  `Papers.arxiv_2302_09013.SubcubeAlg.sampleRandRestriction`

## Source correspondence

- Section 1 (`main.tex:119-121`) and Section 2 (`main.tex:442-529`): `SubcubeAlg`, `queryCost`,
  `ofSampleAlg`, `composeRestriction`, `restrictTo`, `sampleRandRestriction`
- Section 3 (`main.tex:542-544`) and Section 4.1 (`main.tex:792`): `hypergridGraph`
- Section 5 (`main.tex:1395-1464`): `SampleAlg`, `sampleCost`, `ofBatch`, `pullback`

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2302_09013

open Finset ProbabilityTheory
open scoped BigOperators

/-! ### 1. Undirected hypergrid Hamming graph $\mathcal{H}$ -/

section HypergridGraph

/-- Undirected hypergrid Hamming graph $\mathcal{H}$ over `Hypergrid m` with edges
$\{x, x^{(i) \to a}\}$ for $x_i \ne a$ (`main.tex:542-544, 792`). -/
def hypergridGraph {ι : Type*} (m : ι → ℕ) : SimpleGraph (Hypergrid m) where
  Adj x y := ∃ i : ι, x i ≠ y i ∧ ∀ j : ι, j ≠ i → x j = y j
  symm := ⟨fun _ _ ⟨i, hne, hother⟩ ↦ ⟨i, hne.symm, fun j hj ↦ (hother j hj).symm⟩⟩
  loopless := ⟨by rintro x ⟨i, hne, _⟩; exact hne rfl⟩

@[grind =]
lemma hypergridGraph_adj_iff {ι : Type*} {m : ι → ℕ}
    {x y : Hypergrid m} :
    (hypergridGraph m).Adj x y ↔ ∃ i : ι, x i ≠ y i ∧ ∀ j : ι, j ≠ i → x j = y j :=
  by rfl

@[simp, grind =]
lemma hypergridGraph_adj_coordUpdate_iff {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (x : Hypergrid m) (i : ι) (a : ZMod (m i)) :
    (hypergridGraph m).Adj x (coordUpdate x i a) ↔ x i ≠ a := by
  rw [hypergridGraph_adj_iff]
  constructor
  · rintro ⟨k, hne, _⟩
    by_cases hki : k = i
    · subst hki; simpa using hne
    · simp [coordUpdate_of_ne x a hki] at hne
  · intro hne
    exact ⟨i, by simpa using hne, fun j hj ↦ (coordUpdate_of_ne x a hj).symm⟩

lemma hypergridGraph_adj_iff_exists_coordUpdate {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    {x y : Hypergrid m} :
    (hypergridGraph m).Adj x y ↔ ∃ i : ι, ∃ a : ZMod (m i), x i ≠ a ∧ y = coordUpdate x i a := by
  constructor
  · rintro ⟨i, hne, hother⟩
    refine ⟨i, y i, hne, ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · rw [coordUpdate_of_ne x (y i) hji, (hother j hji).symm]
  · rintro ⟨i, a, hne, rfl⟩
    exact (hypergridGraph_adj_coordUpdate_iff x i a).mpr hne

lemma coordUpdate_unique_coord {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    {x : Hypergrid m} {i j : ι} {a : ZMod (m i)} {b : ZMod (m j)}
    (ha : x i ≠ a) (heq : coordUpdate x i a = coordUpdate x j b) :
    i = j := by
  by_contra hij
  have h1 := congrFun heq i
  rw [coordUpdate_same, coordUpdate_of_ne x b hij] at h1
  exact ha h1.symm

end HypergridGraph

/-! ### 2. Product `PMF` for $N$ i.i.d. samples -/

section IIDProduct

/-- Joint distribution $p^{\otimes N}$ of $N$ independent draws from `p : PMF α`. -/
noncomputable def iidPMF {α : Type*} : (N : ℕ) → PMF α → PMF (Fin N → α)
  | 0, _ => PMF.pure Fin.elim0
  | N + 1, p => p.bind fun x ↦ (iidPMF N p).map (Fin.cons x)

@[simp]
lemma iidPMF_zero {α : Type*} (p : PMF α) :
    iidPMF 0 p = PMF.pure Fin.elim0 := by rfl

lemma iidPMF_succ {α : Type*} (N : ℕ) (p : PMF α) :
    iidPMF (N + 1) p = p.bind fun x ↦ (iidPMF N p).map (Fin.cons x) := by rfl

lemma toProbDist_iidPMF {α : Type*} [Finite α] (N : ℕ) (p : PMF α) (xs : Fin N → α) :
    (iidPMF N p).toProbDist xs = ∏ r : Fin N, p.toProbDist (xs r) := by
  classical
  cases nonempty_fintype α
  induction N with
  | zero =>
    have huniq : xs = Fin.elim0 := Subsingleton.elim _ _
    subst huniq
    simp [iidPMF, PMF.toProbDist_apply]
  | succ N ih =>
    rw [iidPMF_succ]
    have hbind : ∀ (q : PMF α) (f : α → PMF (Fin (N + 1) → α)) (y : Fin (N + 1) → α),
        (q.bind f).toProbDist y = ∑ a : α, q.toProbDist a * (f a).toProbDist y := by
      intro q f y
      rw [PMF.toProbDist_apply, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (q.apply_ne_top a)
          ((f a).apply_ne_top y))]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [PMF.toProbDist_apply, ENNReal.toReal_mul]
    rw [hbind, Fin.prod_univ_succ, Finset.sum_eq_single (xs 0)]
    · congr 1
      rw [toProbDist_map, Finset.sum_eq_single (Fin.tail xs)]
      · exact ih (Fin.tail xs)
      · intro ys hys hne
        exfalso
        rw [Finset.mem_filter] at hys
        have heq := congrArg Fin.tail hys.2
        simp only [Fin.tail_cons] at heq
        exact hne heq
      · intro hmem
        exfalso
        apply hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.cons_self_tail xs
    · intro a _ hne
      suffices ((iidPMF N p).map (Fin.cons a)).toProbDist xs = 0 by rw [this, mul_zero]
      rw [toProbDist_map]
      apply Finset.sum_eq_zero
      intro ys hys
      rw [Finset.mem_filter] at hys
      have h0 := congrFun hys.2 0
      simp only [Fin.cons_zero] at h0
      exact absurd h0 hne
    · intro hmem; exact absurd (Finset.mem_univ (xs 0)) hmem

lemma iidPMF_uniform {α : Type*} [Fintype α] [Nonempty α] (N : ℕ) :
    iidPMF N (uniformPMF α) = uniformPMF (Fin N → α) := by
  apply (probDistEquivPMF _).symm.injective
  ext xs
  simp only [probDistEquivPMF_symm_apply]
  rw [toProbDist_iidPMF, toProbDist_uniformPMF]
  simp_rw [toProbDist_uniformPMF]
  simp [Finset.prod_const]

lemma abs_expectPMF_sub_le_tvDistPMF {α : Type*} [Fintype α] (p q : PMF α)
    {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    |expectPMF p f - expectPMF q f| ≤ tvDistPMF p q := by
  have hshift : expectPMF p f - expectPMF q f =
      ∑ x : α, (p.toProbDist x - q.toProbDist x) * (f x - 1 / 2) := by
    have hsum : ∑ x : α, (p.toProbDist x - q.toProbDist x) * (1 / 2 : ℝ) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib,
        p.isProbDist_toProbDist.sum_eq_one, q.isProbDist_toProbDist.sum_eq_one, sub_self, zero_mul]
    rw [expectPMF_def, expectPMF_def, ← Finset.sum_sub_distrib, ← sub_zero (∑ x, _), ← hsum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hshift, tvDistPMF_def]
  calc |∑ x : α, (p.toProbDist x - q.toProbDist x) * (f x - 1 / 2)|
      ≤ ∑ x : α, |(p.toProbDist x - q.toProbDist x) * (f x - 1 / 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : α, |p.toProbDist x - q.toProbDist x| * |f x - 1 / 2| := by
        refine Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ x : α, |p.toProbDist x - q.toProbDist x| * (1 / 2 : ℝ) := by
        refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_le]
        exact ⟨by linarith [hf0 x], by linarith [hf1 x]⟩
    _ = (1 / 2 : ℝ) * ∑ x : α, |p.toProbDist x - q.toProbDist x| := by
        rw [← Finset.sum_mul, mul_comm]

end IIDProduct

/-! ### 3. Randomized sample-access algorithms (`SampleAlg`) -/

section SampleAlgorithms

/-- A randomized adaptive algorithm with i.i.d. sample access to an unknown distribution over `α`,
returning `true` for $\textsf{accept}$ and `false` for $\textsf{reject}$. -/
inductive SampleAlg (α : Type*) : Type _
  | ret : Bool → SampleAlg α
  | sample : (α → SampleAlg α) → SampleAlg α
  | coin : ∀ {k : ℕ}, PMF (Fin (k + 1)) → (Fin (k + 1) → SampleAlg α) → SampleAlg α

/-- Worst-case number of samples drawn by `A : SampleAlg α` across all execution branches. -/
def SampleAlg.sampleCost {α : Type*} [Fintype α] : SampleAlg α → ℕ
  | .ret _ => 0
  | .sample next => 1 + univ.sup fun x ↦ sampleCost (next x)
  | .coin _ next => univ.sup fun i ↦ sampleCost (next i)

@[simp]
lemma SampleAlg.sampleCost_ret {α : Type*} [Fintype α] (b : Bool) :
    (SampleAlg.ret b : SampleAlg α).sampleCost = 0 := by rfl

@[simp]
lemma SampleAlg.sampleCost_sample {α : Type*} [Fintype α] (next : α → SampleAlg α) :
    (SampleAlg.sample next).sampleCost = 1 + univ.sup fun x ↦ (next x).sampleCost := by rfl

@[simp]
lemma SampleAlg.sampleCost_coin {α : Type*} [Fintype α] {k : ℕ}
    (μ : PMF (Fin (k + 1))) (next : Fin (k + 1) → SampleAlg α) :
    (SampleAlg.coin μ next).sampleCost = univ.sup fun i ↦ (next i).sampleCost := by rfl

/-- Output distribution (`PMF Bool`) of running `A : SampleAlg α` on `p : PMF α`. -/
noncomputable def SampleAlg.eval {α : Type*} : SampleAlg α → PMF α → PMF Bool
  | .ret b, _ => PMF.pure b
  | .sample next, p => p.bind fun x ↦ (next x).eval p
  | .coin μ next, p => μ.bind fun i ↦ (next i).eval p

@[simp]
lemma SampleAlg.eval_ret {α : Type*} (b : Bool) (p : PMF α) :
    (SampleAlg.ret b).eval p = PMF.pure b := by rfl

@[simp]
lemma SampleAlg.eval_sample {α : Type*} (next : α → SampleAlg α) (p : PMF α) :
    (SampleAlg.sample next).eval p = p.bind fun x ↦ (next x).eval p := by rfl

@[simp]
lemma SampleAlg.eval_coin {α : Type*} {k : ℕ}
    (μ : PMF (Fin (k + 1))) (next : Fin (k + 1) → SampleAlg α) (p : PMF α) :
    (SampleAlg.coin μ next).eval p = μ.bind fun i ↦ (next i).eval p := by rfl

/-- Acceptance probability $\Pr[A(p) = \textsf{accept}]$ of `A : SampleAlg α` on `p`. -/
noncomputable def SampleAlg.acceptProb {α : Type*} (A : SampleAlg α) (p : PMF α) : ℝ :=
  (A.eval p).toProbDist true

/-- Rejection probability $\Pr[A(p) = \textsf{reject}]$ of `A : SampleAlg α` on `p`. -/
noncomputable def SampleAlg.rejectProb {α : Type*} (A : SampleAlg α) (p : PMF α) : ℝ :=
  (A.eval p).toProbDist false

lemma SampleAlg.acceptProb_def {α : Type*} (A : SampleAlg α) (p : PMF α) :
    A.acceptProb p = (A.eval p).toProbDist true := by rfl

lemma SampleAlg.rejectProb_def {α : Type*} (A : SampleAlg α) (p : PMF α) :
    A.rejectProb p = (A.eval p).toProbDist false := by rfl

lemma SampleAlg.acceptProb_add_rejectProb {α : Type*} (A : SampleAlg α) (p : PMF α) :
    A.acceptProb p + A.rejectProb p = 1 := by
  have h := (A.eval p).isProbDist_toProbDist.sum_eq_one
  rw [Fintype.sum_bool] at h
  linarith [SampleAlg.acceptProb_def A p, SampleAlg.rejectProb_def A p]

lemma SampleAlg.acceptProb_nonneg {α : Type*} (A : SampleAlg α) (p : PMF α) :
    0 ≤ A.acceptProb p :=
  (A.eval p).toProbDist_nonneg true

lemma SampleAlg.rejectProb_nonneg {α : Type*} (A : SampleAlg α) (p : PMF α) :
    0 ≤ A.rejectProb p :=
  (A.eval p).toProbDist_nonneg false

/-- Non-adaptive sample algorithm drawing `N` i.i.d. samples and applying `decide`. -/
def SampleAlg.ofBatch {α : Type*} : (N : ℕ) → ((Fin N → α) → Bool) → SampleAlg α
  | 0, decide => .ret (decide Fin.elim0)
  | N + 1, decide => .sample fun x ↦ ofBatch N (fun xs ↦ decide (Fin.cons x xs))

lemma SampleAlg.sampleCost_ofBatch_le {α : Type*} [Fintype α] (N : ℕ)
    (decide : (Fin N → α) → Bool) :
    (SampleAlg.ofBatch N decide).sampleCost ≤ N := by
  induction N with
  | zero => simp [ofBatch]
  | succ N ih =>
    simp only [ofBatch, sampleCost_sample, Nat.add_comm 1]
    exact Nat.add_le_add_right (Finset.sup_le fun x _ ↦ ih _) 1

lemma SampleAlg.eval_ofBatch {α : Type*} (N : ℕ) (decide : (Fin N → α) → Bool) (p : PMF α) :
    (SampleAlg.ofBatch N decide).eval p = (iidPMF N p).map decide := by
  induction N with
  | zero => simp [ofBatch, iidPMF, PMF.pure_map]
  | succ N ih =>
    simp only [ofBatch, eval_sample, iidPMF_succ, ih, PMF.map_bind]
    refine congrArg (p.bind ·) (funext fun x ↦ ?_)
    simp [PMF.map_comp, Function.comp_def]

/-- Simulating `B : SampleAlg β` using sample access to `α` via a randomized channel
`sim : α → PMF β` (`main.tex:1464`). -/
noncomputable def SampleAlg.pullback {α β : Type*} [Fintype β] [Nonempty β]
    (sim : α → PMF β) : SampleAlg β → SampleAlg α
  | .ret b => .ret b
  | .sample next =>
    let e : β ≃ Fin (Fintype.card β - 1 + 1) :=
      (Fintype.equivFin β).trans (finCongr (Nat.sub_add_cancel Fintype.card_pos).symm)
    .sample fun x ↦ .coin ((sim x).map e) fun i ↦ pullback sim (next (e.symm i))
  | .coin μ next => .coin μ fun i ↦ pullback sim (next i)

lemma SampleAlg.sampleCost_pullback_le {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (sim : α → PMF β) (B : SampleAlg β) :
    (B.pullback sim).sampleCost ≤ B.sampleCost := by
  induction B with
  | ret b => simp [pullback]
  | sample next ih =>
    simp only [pullback, sampleCost_sample, sampleCost_coin]
    refine Nat.add_le_add_left (Finset.sup_le fun x _ ↦ Finset.sup_le fun i _ ↦ ?_) 1
    exact (ih _).trans (Finset.le_sup (f := fun y ↦ (next y).sampleCost) (mem_univ _))
  | coin μ next ih =>
    simp only [pullback, sampleCost_coin]
    exact Finset.sup_le fun i _ ↦ (ih i).trans (Finset.le_sup (f := fun j ↦ (next j).sampleCost)
      (mem_univ i))

lemma SampleAlg.eval_pullback {α β : Type*} [Fintype β] [Nonempty β]
    (sim : α → PMF β) (B : SampleAlg β) (p : PMF α) :
    (B.pullback sim).eval p = B.eval (p.bind sim) := by
  induction B with
  | ret b => simp [pullback]
  | sample next ih =>
    simp only [pullback, eval_sample, eval_coin, PMF.bind_bind]
    refine congrArg (p.bind ·) (funext fun x ↦ ?_)
    rw [PMF.bind_map]
    refine congrArg ((sim x).bind ·) (funext fun y ↦ ?_)
    simp [Function.comp_def, ih]
  | coin μ next ih =>
    simp only [pullback, eval_coin]
    exact congrArg (μ.bind ·) (funext fun i ↦ ih i)

/-- Simulation of a cost-$\le N$ `SampleAlg α` on a pre-drawn tuple `xs : Fin N → α`. -/
noncomputable def SampleAlg.evalOnSamples {α : Type*} :
    SampleAlg α → {N : ℕ} → (Fin N → α) → PMF Bool
  | .ret b, _, _ => PMF.pure b
  | .sample _, 0, _ => PMF.pure false
  | .sample next, _ + 1, xs => evalOnSamples (next (xs 0)) (Fin.tail xs)
  | .coin μ next, _, xs => μ.bind fun i ↦ evalOnSamples (next i) xs

lemma SampleAlg.eval_eq_bind_iidPMF {α : Type*} [Fintype α] (A : SampleAlg α)
    {N : ℕ} (hN : A.sampleCost ≤ N) (p : PMF α) :
    A.eval p = (iidPMF N p).bind (fun xs ↦ A.evalOnSamples xs) := by
  induction A generalizing N with
  | ret b =>
    simp [evalOnSamples]
  | sample next ih =>
    cases N with
    | zero =>
      simp only [sampleCost_sample] at hN
      omega
    | succ M =>
      simp only [sampleCost_sample] at hN
      have hsup : ∀ x : α, (next x).sampleCost ≤ M := fun x ↦
        (Finset.le_sup (f := fun y ↦ (next y).sampleCost) (mem_univ x)).trans (by omega)
      simp only [eval_sample, iidPMF_succ, PMF.bind_bind, PMF.bind_map]
      refine congrArg (p.bind ·) (funext fun x ↦ ?_)
      rw [ih x (hsup x)]
      rfl
  | coin μ next ih =>
    simp only [sampleCost_coin] at hN
    have hsup : ∀ i, (next i).sampleCost ≤ N := fun i ↦
      (Finset.le_sup (f := fun j ↦ (next j).sampleCost) (mem_univ i)).trans hN
    simp only [eval_coin, evalOnSamples]
    rw [PMF.bind_comm]
    exact congrArg (μ.bind ·) (funext fun i ↦ ih i (hsup i))

/-- Data-processing inequality for any adaptive randomized `SampleAlg`: if `A.sampleCost ≤ N`,
then $|A.\mathrm{acceptProb}(p) - A.\mathrm{acceptProb}(q)| \le d_{\mathrm{TV}}(p^{\otimes N},
q^{\otimes N})$. -/
lemma SampleAlg.abs_acceptProb_sub_le_tvDist_iidPMF {α : Type*} [Fintype α]
    (A : SampleAlg α) {N : ℕ} (hN : A.sampleCost ≤ N) (p q : PMF α) :
    |A.acceptProb p - A.acceptProb q| ≤ tvDistPMF (iidPMF N p) (iidPMF N q) := by
  have heq (r : PMF α) : A.acceptProb r =
      expectPMF (iidPMF N r) (fun xs ↦ (A.evalOnSamples xs).toProbDist true) := by
    rw [SampleAlg.acceptProb_def, A.eval_eq_bind_iidPMF hN r]
    have h := expectPMF_bind (iidPMF N r) (fun xs ↦ A.evalOnSamples xs)
      (fun b : Bool ↦ if b = true then (1 : ℝ) else 0)
    have h1 (ν : PMF Bool) :
        expectPMF ν (fun b : Bool ↦ if b = true then (1 : ℝ) else 0) = ν.toProbDist true := by
      rw [expectPMF_def, Fintype.sum_bool]
      simp
    simpa [h1] using h
  rw [heq p, heq q]
  exact abs_expectPMF_sub_le_tvDistPMF (iidPMF N p) (iidPMF N q)
    (fun xs ↦ (A.evalOnSamples xs).toProbDist_nonneg true)
    (fun xs ↦ (A.evalOnSamples xs).isProbDist_toProbDist.le_one true)

end SampleAlgorithms

/-! ### 4. Randomized subcube-conditioning query algorithms (`SubcubeAlg`) -/

section SubcubeAlgorithms

/-- A randomized adaptive algorithm with subcube conditional query access to an unknown
distribution over `Hypergrid m` (`main.tex:119-121, 442-482`), returning `true` for
$\textsf{accept}$ and `false` for $\textsf{reject}$. -/
inductive SubcubeAlg {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ) : Type _
  | ret : Bool → SubcubeAlg m
  | query : (ρ : Restriction m) → (Hypergrid (fun i : stars ρ ↦ m i.1) → SubcubeAlg m) →
      SubcubeAlg m
  | coin : ∀ {k : ℕ}, PMF (Fin (k + 1)) → (Fin (k + 1) → SubcubeAlg m) → SubcubeAlg m

/-- Worst-case number of subcube conditional queries made by `A : SubcubeAlg m`. -/
def SubcubeAlg.queryCost {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] : SubcubeAlg m → ℕ
  | .ret _ => 0
  | .query _ next => 1 + univ.sup fun v ↦ queryCost (next v)
  | .coin _ next => univ.sup fun i ↦ queryCost (next i)

@[simp]
lemma SubcubeAlg.queryCost_ret {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (b : Bool) :
    (SubcubeAlg.ret b : SubcubeAlg m).queryCost = 0 := by rfl

@[simp]
lemma SubcubeAlg.queryCost_query {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (ρ : Restriction m)
    (next : Hypergrid (fun i : stars ρ ↦ m i.1) → SubcubeAlg m) :
    (SubcubeAlg.query ρ next).queryCost = 1 + univ.sup fun v ↦ (next v).queryCost := by rfl

@[simp]
lemma SubcubeAlg.queryCost_coin {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {k : ℕ} (μ : PMF (Fin (k + 1))) (next : Fin (k + 1) → SubcubeAlg m) :
    (SubcubeAlg.coin μ next).queryCost = univ.sup fun i ↦ (next i).queryCost := by rfl

/-- Output distribution (`PMF Bool`) of running `A : SubcubeAlg m` on `p : PMF (Hypergrid m)`. -/
noncomputable def SubcubeAlg.eval {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] : SubcubeAlg m → PMF (Hypergrid m) → PMF Bool
  | .ret b, _ => PMF.pure b
  | .query ρ next, p => (condPMF p ρ).bind fun v ↦ (next v).eval p
  | .coin μ next, p => μ.bind fun i ↦ (next i).eval p

@[simp]
lemma SubcubeAlg.eval_ret {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (b : Bool) (p : PMF (Hypergrid m)) :
    (SubcubeAlg.ret b : SubcubeAlg m).eval p = PMF.pure b := by rfl

@[simp]
lemma SubcubeAlg.eval_query {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (ρ : Restriction m)
    (next : Hypergrid (fun i : stars ρ ↦ m i.1) → SubcubeAlg m) (p : PMF (Hypergrid m)) :
    (SubcubeAlg.query ρ next).eval p = (condPMF p ρ).bind fun v ↦ (next v).eval p := by rfl

@[simp]
lemma SubcubeAlg.eval_coin {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {k : ℕ} (μ : PMF (Fin (k + 1))) (next : Fin (k + 1) → SubcubeAlg m)
    (p : PMF (Hypergrid m)) :
    (SubcubeAlg.coin μ next).eval p = μ.bind fun i ↦ (next i).eval p := by rfl

/-- Acceptance probability $\Pr[A(p) = \textsf{accept}]$ of `A : SubcubeAlg m` on `p`. -/
noncomputable def SubcubeAlg.acceptProb {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (A : SubcubeAlg m) (p : PMF (Hypergrid m)) : ℝ :=
  (A.eval p).toProbDist true

/-- Rejection probability $\Pr[A(p) = \textsf{reject}]$ of `A : SubcubeAlg m` on `p`. -/
noncomputable def SubcubeAlg.rejectProb {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (A : SubcubeAlg m) (p : PMF (Hypergrid m)) : ℝ :=
  (A.eval p).toProbDist false

lemma SubcubeAlg.acceptProb_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (A : SubcubeAlg m) (p : PMF (Hypergrid m)) :
    A.acceptProb p = (A.eval p).toProbDist true := by rfl

lemma SubcubeAlg.rejectProb_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (A : SubcubeAlg m) (p : PMF (Hypergrid m)) :
    A.rejectProb p = (A.eval p).toProbDist false := by rfl

lemma SubcubeAlg.acceptProb_add_rejectProb {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (A : SubcubeAlg m) (p : PMF (Hypergrid m)) :
    A.acceptProb p + A.rejectProb p = 1 := by
  have h := (A.eval p).isProbDist_toProbDist.sum_eq_one
  rw [Fintype.sum_bool] at h
  linarith [SubcubeAlg.acceptProb_def A p, SubcubeAlg.rejectProb_def A p]

/-- Simulating a sample-access algorithm `A : SampleAlg (Hypergrid (fun i : stars ρ ↦ m i.1))`
on the subcube-conditioned distribution `condPMF p ρ` (`main.tex:519`). -/
def SubcubeAlg.ofSampleAlg {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (ρ : Restriction m) : SampleAlg (Hypergrid (fun i : stars ρ ↦ m i.1)) → SubcubeAlg m
  | .ret b => .ret b
  | .sample next => .query ρ fun v ↦ ofSampleAlg ρ (next v)
  | .coin μ next => .coin μ fun i ↦ ofSampleAlg ρ (next i)

@[simp]
lemma SubcubeAlg.queryCost_ofSampleAlg {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (ρ : Restriction m)
    (A : SampleAlg (Hypergrid (fun i : stars ρ ↦ m i.1))) :
    (SubcubeAlg.ofSampleAlg ρ A).queryCost = A.sampleCost := by
  induction A with
  | ret b => rfl
  | sample next ih =>
    simp only [ofSampleAlg, queryCost_query, SampleAlg.sampleCost_sample, ih]
  | coin μ next ih =>
    simp only [ofSampleAlg, queryCost_coin, SampleAlg.sampleCost_coin, ih]

@[simp]
lemma SubcubeAlg.eval_ofSampleAlg {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (ρ : Restriction m)
    (A : SampleAlg (Hypergrid (fun i : stars ρ ↦ m i.1))) (p : PMF (Hypergrid m)) :
    (SubcubeAlg.ofSampleAlg ρ A).eval p = A.eval (condPMF p ρ) := by
  induction A with
  | ret b => rfl
  | sample next ih =>
    simp only [ofSampleAlg, eval_query, SampleAlg.eval_sample, ih]
  | coin μ next ih =>
    simp only [ofSampleAlg, eval_coin, SampleAlg.eval_coin, ih]

/-- Composing an outer restriction $\rho$ on `ι` with an inner restriction $\rho'$ on `stars ρ`
(`main.tex:528`). -/
def composeRestriction {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (ρ : Restriction m) (ρ' : Restriction (fun i : stars ρ ↦ m i.1)) : Restriction m :=
  fun i ↦ if h : i ∈ stars ρ then ρ' ⟨i, h⟩ else ρ i

lemma composeRestriction_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (ρ : Restriction m) (ρ' : Restriction (fun i : stars ρ ↦ m i.1)) :
    composeRestriction ρ ρ' = fun i ↦ if h : i ∈ stars ρ then ρ' ⟨i, h⟩ else ρ i := by rfl

@[simp, grind =]
lemma composeRestriction_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (ρ : Restriction m) (ρ' : Restriction (fun i : stars ρ ↦ m i.1)) (i : ι) :
    composeRestriction ρ ρ' i = if h : i ∈ stars ρ then ρ' ⟨i, h⟩ else ρ i := by rfl

lemma mem_stars_composeRestriction_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (ρ : Restriction m) (ρ' : Restriction (fun i : stars ρ ↦ m i.1)) (i : ι) :
    i ∈ stars (composeRestriction ρ ρ') ↔ ∃ hi : i ∈ stars ρ, ⟨i, hi⟩ ∈ stars ρ' := by
  rw [mem_stars_iff, composeRestriction_apply]
  split_ifs with hi
  · simp [hi]
  · refine ⟨fun h ↦ ?_, fun ⟨h, _⟩ ↦ absurd h hi⟩
    have hne : ρ i ≠ none := fun hnone ↦ hi ((mem_stars_iff ρ i).mpr hnone)
    exact absurd h hne

/-- Equivalence between `Hypergrid` on `stars (composeRestriction ρ ρ')` and `Hypergrid` on
`stars ρ'`. -/
def starsComposeEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (ρ : Restriction m) (ρ' : Restriction (fun i : stars ρ ↦ m i.1)) :
    Hypergrid (fun k : stars (composeRestriction ρ ρ') ↦ m k.1) ≃
      Hypergrid (fun j : stars ρ' ↦ m j.1.1) where
  toFun w j := w ⟨j.1.1, (mem_stars_composeRestriction_iff ρ ρ' j.1.1).mpr ⟨j.1.2, j.2⟩⟩
  invFun u k :=
    let hk := (mem_stars_composeRestriction_iff ρ ρ' k.1).mp k.2
    u ⟨⟨k.1, hk.1⟩, hk.2⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

lemma extendRestriction_composeRestriction {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (ρ : Restriction m) (ρ' : Restriction (fun i : stars ρ ↦ m i.1))
    (w : Hypergrid (fun k : stars (composeRestriction ρ ρ') ↦ m k.1)) :
    extendRestriction (composeRestriction ρ ρ') w =
      extendRestriction ρ (extendRestriction ρ' (starsComposeEquiv ρ ρ' w)) := by
  ext i
  by_cases hi : i ∈ stars ρ
  · rw [extendRestriction_mem_stars ρ _ ⟨i, hi⟩]
    by_cases hi' : (⟨i, hi⟩ : stars ρ) ∈ stars ρ'
    · have hcomp : i ∈ stars (composeRestriction ρ ρ') :=
        (mem_stars_composeRestriction_iff ρ ρ' i).mpr ⟨hi, hi'⟩
      rw [extendRestriction_mem_stars (composeRestriction ρ ρ') w ⟨i, hcomp⟩,
        extendRestriction_mem_stars ρ' _ ⟨⟨i, hi⟩, hi'⟩]
      rfl
    · have hcomp : i ∉ stars (composeRestriction ρ ρ') := by
        rw [mem_stars_composeRestriction_iff]; rintro ⟨_, h⟩; exact hi' h
      cases hval : ρ' ⟨i, hi⟩ with
      | none => exact absurd ((mem_stars_iff ρ' ⟨i, hi⟩).mpr hval) hi'
      | some a =>
        rw [extendRestriction_eq_some ρ' _ hval]
        have hval2 : composeRestriction ρ ρ' i = some a := by simp [hi, hval]
        exact extendRestriction_eq_some (composeRestriction ρ ρ') w hval2
  · have hcomp : i ∉ stars (composeRestriction ρ ρ') := by
      rw [mem_stars_composeRestriction_iff]; rintro ⟨h, _⟩; exact hi h
    cases hval : ρ i with
    | none => exact absurd ((mem_stars_iff ρ i).mpr hval) hi
    | some a =>
      have hval2 : composeRestriction ρ ρ' i = some a := by simp [hi, hval]
      rw [extendRestriction_eq_some (composeRestriction ρ ρ') w hval2,
        extendRestriction_eq_some ρ _ hval]

/-- Conditioning `condPMF p ρ` further on `ρ'` coincides with conditioning `p` on
`composeRestriction ρ ρ'` (`main.tex:528`). -/
lemma condPMF_condPMF {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (ρ : Restriction m)
    (ρ' : Restriction (fun i : stars ρ ↦ m i.1)) :
    (condPMF p (composeRestriction ρ ρ')).map (starsComposeEquiv ρ ρ') =
      condPMF (condPMF p ρ) ρ' := by
  have hmap_unif :
      (uniformPMF (Hypergrid (fun k : stars (composeRestriction ρ ρ') ↦ m k.1))).map
        (starsComposeEquiv ρ ρ') =
      uniformPMF (Hypergrid (fun j : stars ρ' ↦ m j.1.1)) := by
    apply (probDistEquivPMF _).symm.injective
    ext u
    simp only [probDistEquivPMF_symm_apply]
    rw [toProbDist_map, toProbDist_uniformPMF,
      Finset.sum_eq_single ((starsComposeEquiv ρ ρ').symm u)]
    · rw [toProbDist_uniformPMF, Fintype.card_congr (starsComposeEquiv ρ ρ')]
    · intro w hw hne
      exfalso
      rw [Finset.mem_filter] at hw
      exact hne ((starsComposeEquiv ρ ρ').eq_symm_apply.mpr hw.2)
    · intro hmem; exfalso; apply hmem; simp
  by_cases hρ0 : subgridMass p ρ = 0
  · have hρ0' := hρ0
    rw [subgridMass_def] at hρ0'
    have hall0 : ∀ v : Hypergrid (fun i : stars ρ ↦ m i.1),
        p.toProbDist (extendRestriction ρ v) = 0 :=
      fun v ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ p.toProbDist_nonneg _)).mp hρ0' v
        (mem_univ v)
    have hcomp0 : subgridMass p (composeRestriction ρ ρ') = 0 := by
      rw [subgridMass_def]
      exact Finset.sum_eq_zero fun w _ ↦ by rw [extendRestriction_composeRestriction, hall0]
    rw [condPMF_of_subgridMass_eq_zero p hρ0, condPMF_uniform,
      condPMF_of_subgridMass_eq_zero p hcomp0, hmap_unif]
  · have hρpos : 0 < subgridMass p ρ :=
      lt_of_le_of_ne (subgridMass_nonneg p ρ) (Ne.symm hρ0)
    have hmass_rel : subgridMass (condPMF p ρ) ρ' =
        subgridMass p (composeRestriction ρ ρ') / subgridMass p ρ := by
      rw [subgridMass_def, subgridMass_def, Finset.sum_div]
      simp_rw [toProbDist_condPMF_of_pos p hρpos]
      exact (Equiv.sum_comp (starsComposeEquiv ρ ρ')
        (fun u ↦ p.toProbDist (extendRestriction ρ (extendRestriction ρ' u)) /
          subgridMass p ρ)).symm.trans
        (Finset.sum_congr rfl fun w _ ↦ by rw [extendRestriction_composeRestriction])
    by_cases hcomp0 : subgridMass p (composeRestriction ρ ρ') = 0
    · have hinner0 : subgridMass (condPMF p ρ) ρ' = 0 := by rw [hmass_rel, hcomp0, zero_div]
      rw [condPMF_of_subgridMass_eq_zero p hcomp0, condPMF_of_subgridMass_eq_zero _ hinner0,
        hmap_unif]
    · have hcomppos : 0 < subgridMass p (composeRestriction ρ ρ') :=
        lt_of_le_of_ne (subgridMass_nonneg p _) (Ne.symm hcomp0)
      have hinnerpos : 0 < subgridMass (condPMF p ρ) ρ' := by
        rw [hmass_rel]; exact div_pos hcomppos hρpos
      apply (probDistEquivPMF _).symm.injective
      ext u
      simp only [probDistEquivPMF_symm_apply]
      rw [toProbDist_map, toProbDist_condPMF_of_pos _ hinnerpos,
        toProbDist_condPMF_of_pos p hρpos, hmass_rel,
        Finset.sum_eq_single ((starsComposeEquiv ρ ρ').symm u)]
      · rw [toProbDist_condPMF_of_pos p hcomppos, extendRestriction_composeRestriction,
          Equiv.apply_symm_apply]
        field_simp [hρpos.ne', hcomppos.ne']
      · intro w hw hne
        exfalso
        rw [Finset.mem_filter] at hw
        exact hne ((starsComposeEquiv ρ ρ').eq_symm_apply.mpr hw.2)
      · intro hmem; exfalso; apply hmem; simp

/-- Simulating a recursive subcube algorithm `B : SubcubeAlg (fun i : stars ρ ↦ m i.1)` on
`condPMF p ρ` using subcube queries to `p` (`main.tex:528`). -/
def SubcubeAlg.restrictTo {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (ρ : Restriction m) : SubcubeAlg (fun i : stars ρ ↦ m i.1) → SubcubeAlg m
  | .ret b => .ret b
  | .query ρ' next =>
    .query (composeRestriction ρ ρ') fun w ↦ restrictTo ρ (next (starsComposeEquiv ρ ρ' w))
  | .coin μ next => .coin μ fun i ↦ restrictTo ρ (next i)

@[simp]
lemma SubcubeAlg.queryCost_restrictTo {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (ρ : Restriction m) (B : SubcubeAlg (fun i : stars ρ ↦ m i.1)) :
    (SubcubeAlg.restrictTo ρ B).queryCost = B.queryCost := by
  induction B with
  | ret b => rfl
  | query ρ' next ih =>
    simp only [restrictTo, queryCost_query, ih]
    congr 1
    apply le_antisymm
    · exact Finset.sup_le fun w _ ↦ Finset.le_sup (f := fun u ↦ (next u).queryCost)
        (mem_univ (starsComposeEquiv ρ ρ' w))
    · exact Finset.sup_le fun u _ ↦ by
        have h := Finset.le_sup (f := fun w ↦ (next (starsComposeEquiv ρ ρ' w)).queryCost)
          (mem_univ ((starsComposeEquiv ρ ρ').symm u))
        simpa using h
  | coin μ next ih =>
    simp only [restrictTo, queryCost_coin, ih]

@[simp]
lemma SubcubeAlg.eval_restrictTo {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (ρ : Restriction m) (B : SubcubeAlg (fun i : stars ρ ↦ m i.1))
    (p : PMF (Hypergrid m)) :
    (SubcubeAlg.restrictTo ρ B).eval p = B.eval (condPMF p ρ) := by
  induction B with
  | ret b => rfl
  | query ρ' next ih =>
    simp only [restrictTo, eval_query, ih, ← condPMF_condPMF p ρ ρ', PMF.bind_map]
    rfl
  | coin μ next ih =>
    simp only [restrictTo, eval_coin, ih]

/-- All-stars restriction $\rho_i = *$ for every $i \in \iota$, whose conditioned distribution
equals `p` up to the canonical bijection `stars ≃ ι`. -/
def allStarsRestriction {ι : Type*} {m : ι → ℕ} : Restriction m :=
  fun _ ↦ none

@[simp]
lemma stars_allStarsRestriction {ι : Type*} [Fintype ι] {m : ι → ℕ} :
    stars (allStarsRestriction (ι := ι) (m := m)) = univ := by
  ext i; simp [allStarsRestriction]

/-- Sampling a single random restriction $\rho \sim \mathcal{D}_\sigma(p)$ inside `SubcubeAlg m`
using 1 full-grid query (`allStarsRestriction`) and internal Bernoulli coins (`main.tex:184-193,
458, 469`). -/
noncomputable def SubcubeAlg.sampleRandRestriction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (next : Restriction m → SubcubeAlg m) : SubcubeAlg m :=
  let e : Finset ι ≃ Fin (Fintype.card (Finset ι) - 1 + 1) :=
    (Fintype.equivFin (Finset ι)).trans (finCongr (Nat.sub_add_cancel Fintype.card_pos).symm)
  .coin ((bernoulliSubsetPMF σ hσ0 hσ1).map e) fun idx ↦
    .query allStarsRestriction fun v ↦
      next (mkRestriction (e.symm idx) (extendRestriction allStarsRestriction v))

lemma SubcubeAlg.queryCost_sampleRandRestriction_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (next : Restriction m → SubcubeAlg m) :
    (SubcubeAlg.sampleRandRestriction σ hσ0 hσ1 next).queryCost ≤
      1 + univ.sup fun ρ ↦ (next ρ).queryCost := by
  simp only [sampleRandRestriction, queryCost_coin, queryCost_query]
  refine Finset.sup_le fun idx _ ↦ Nat.add_le_add_left (Finset.sup_le fun v _ ↦ ?_) 1
  exact Finset.le_sup (f := fun ρ ↦ (next ρ).queryCost) (mem_univ _)

lemma map_extendRestriction_allStarsRestriction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) :
    (condPMF p allStarsRestriction).map (extendRestriction allStarsRestriction) = p := by
  have hmatch : ∀ x : Hypergrid m, MatchesRestriction allStarsRestriction x := by
    intro x
    rw [matchesRestriction_iff]
    intro i a h
    simp [allStarsRestriction] at h
  have hmass : subgridMass p allStarsRestriction = 1 := by
    rw [subgridMass_def]
    let e : Hypergrid (fun i : stars (allStarsRestriction (m := m)) ↦ m i.1) ≃ Hypergrid m :=
      { toFun := extendRestriction allStarsRestriction
        invFun := fun x i ↦ x i.1
        left_inv := fun v ↦ by ext i; exact extendRestriction_mem_stars _ v i
        right_inv := fun x ↦ extendRestriction_proj (hmatch x) }
    rw [← p.isProbDist_toProbDist.sum_eq_one]
    exact Equiv.sum_comp e p.toProbDist
  have hpos : 0 < subgridMass p allStarsRestriction := by rw [hmass]; norm_num
  apply (probDistEquivPMF _).symm.injective
  ext x
  simp only [probDistEquivPMF_symm_apply]
  rw [toProbDist_map, Finset.sum_eq_single (fun i : stars allStarsRestriction ↦ x i.1)]
  · rw [toProbDist_condPMF_of_pos p hpos, hmass, div_one, extendRestriction_proj (hmatch x)]
  · intro v hv hne
    exfalso
    rw [Finset.mem_filter] at hv
    apply hne
    ext i
    have h1 := congrFun hv.2 i.1
    rwa [extendRestriction_mem_stars] at h1
  · intro hmem
    exfalso
    apply hmem
    simp [extendRestriction_proj (hmatch x)]

lemma SubcubeAlg.eval_sampleRandRestriction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (next : Restriction m → SubcubeAlg m) (p : PMF (Hypergrid m)) :
    (SubcubeAlg.sampleRandRestriction σ hσ0 hσ1 next).eval p =
      (randRestrictionPMF σ hσ0 hσ1 p).bind (fun ρ ↦ (next ρ).eval p) := by
  simp only [sampleRandRestriction, eval_coin, eval_query, randRestrictionPMF_def, PMF.bind_bind,
    PMF.bind_map]
  refine congrArg ((bernoulliSubsetPMF σ hσ0 hσ1).bind ·) (funext fun S ↦ ?_)
  have hinner : p.bind ((fun ρ ↦ (next ρ).eval p) ∘ mkRestriction S) =
      ((condPMF p allStarsRestriction).map (extendRestriction allStarsRestriction)).bind
        ((fun ρ ↦ (next ρ).eval p) ∘ mkRestriction S) := by
    rw [map_extendRestriction_allStarsRestriction p]
  rw [hinner]
  simp [PMF.bind_map, Function.comp_def]

end SubcubeAlgorithms

end Papers.arxiv_2302_09013
