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

public import Papers.arxiv_2302_09013.SampleCombinators

/-!
# Subcube Algorithm Combinators and Coordinate Prefix Conditioning

Reusable combinators for `SubcubeAlg` and the coordinate prefix-conditioning total variation
telescoping inequality for Xi Chen and Cassandra Marcussen, *"Uniformity Testing over Hypergrids
with Subcube Conditioning"* (`arXiv:2302.09013v2`), Section 2 (`main.tex:442-506, 519, 528`):

- **`SubcubeAlg` combinators**: sequencing (`bindBool`, `andThen`, `allFin`), independent runs and
  majority amplification (`seqRuns`, `majorityVote`), 1D marginal query simulation
  (`ofMarginalSampleAlg`), uniform index coin (`sampleUniformFin`), and full-grid sampling
  (`sampleFullGrid`).
- **Prefix-conditioning TV telescoping**: `prefixRestr`, `map_coord_uniformPMF_hypergrid`, and
  `tvDistUniform_le_sum_prefix`.

## Main declarations

- `Papers.arxiv_2302_09013.SubcubeAlg.bindBool`, `Papers.arxiv_2302_09013.SubcubeAlg.andThen`,
  `Papers.arxiv_2302_09013.SubcubeAlg.allFin`, `Papers.arxiv_2302_09013.SubcubeAlg.seqRuns`,
  `Papers.arxiv_2302_09013.SubcubeAlg.majorityVote`,
  `Papers.arxiv_2302_09013.SubcubeAlg.ofMarginalSampleAlg`,
  `Papers.arxiv_2302_09013.SubcubeAlg.sampleUniformFin`,
  `Papers.arxiv_2302_09013.SubcubeAlg.sampleFullGrid`
- `Papers.arxiv_2302_09013.prefixRestr`,
  `Papers.arxiv_2302_09013.mem_stars_prefixRestr`,
  `Papers.arxiv_2302_09013.map_coord_uniformPMF_hypergrid`,
  `Papers.arxiv_2302_09013.tvDistUniform_le_sum_prefix`

## Source correspondence

- Section 2 (`main.tex:442-506, 519, 528`): `SubcubeAlg` combinators and prefix conditioning.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2302_09013

open Finset ProbabilityTheory
open scoped BigOperators

/-! ### 1. `SubcubeAlg` combinators and 1D marginal simulation -/

section SubcubeAlgCombinators

lemma SubcubeAlg.acceptProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (A : SubcubeAlg m) (p : PMF (Hypergrid m)) : 0 ≤ A.acceptProb p := by
  rw [SubcubeAlg.acceptProb_def]; exact (A.eval p).toProbDist_nonneg true

lemma SubcubeAlg.rejectProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (A : SubcubeAlg m) (p : PMF (Hypergrid m)) : 0 ≤ A.rejectProb p := by
  rw [SubcubeAlg.rejectProb_def]; exact (A.eval p).toProbDist_nonneg false

lemma SubcubeAlg.acceptProb_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (A : SubcubeAlg m) (p : PMF (Hypergrid m)) : A.acceptProb p ≤ 1 := by
  linarith [A.acceptProb_add_rejectProb p, A.rejectProb_nonneg p]

/-- Sequencing a subcube algorithm with a Boolean continuation. -/
def SubcubeAlg.bindBool {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ} :
    SubcubeAlg m → (Bool → SubcubeAlg m) → SubcubeAlg m
  | .ret b, cont => cont b
  | .query ρ next, cont => .query ρ fun v ↦ bindBool (next v) cont
  | .coin μ next, cont => .coin μ fun i ↦ bindBool (next i) cont

lemma SubcubeAlg.queryCost_bindBool_le {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (A : SubcubeAlg m) (cont : Bool → SubcubeAlg m) :
    (A.bindBool cont).queryCost ≤
      A.queryCost + max (cont true).queryCost (cont false).queryCost := by
  induction A with
  | ret b => cases b <;> simp [bindBool]
  | query ρ next ih =>
    simp only [bindBool, queryCost_query, Nat.add_assoc]
    exact Nat.add_le_add_left (Finset.sup_le fun v _ ↦ (ih v).trans
      (Nat.add_le_add_right (Finset.le_sup (f := fun w ↦ (next w).queryCost) (mem_univ v)) _)) 1
  | coin μ next ih =>
    simp only [bindBool, queryCost_coin]
    exact Finset.sup_le fun i _ ↦ (ih i).trans
      (Nat.add_le_add_right (Finset.le_sup (f := fun j ↦ (next j).queryCost) (mem_univ i)) _)

lemma SubcubeAlg.eval_bindBool {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (A : SubcubeAlg m) (cont : Bool → SubcubeAlg m)
    (p : PMF (Hypergrid m)) :
    (A.bindBool cont).eval p = (A.eval p).bind (fun b ↦ (cont b).eval p) := by
  induction A with
  | ret b => simp [bindBool]
  | query ρ next ih => simp [bindBool, ih, PMF.bind_bind]
  | coin μ next ih => simp [bindBool, ih, PMF.bind_bind]

/-- Short-circuit sequential conjunction of two subcube algorithms. -/
def SubcubeAlg.andThen {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (A B : SubcubeAlg m) : SubcubeAlg m :=
  A.bindBool (fun b ↦ if b then B else .ret false)

lemma SubcubeAlg.queryCost_andThen_le {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (A B : SubcubeAlg m) :
    (A.andThen B).queryCost ≤ A.queryCost + B.queryCost := by
  simpa [andThen] using A.queryCost_bindBool_le (fun b ↦ if b then B else .ret false)

lemma SubcubeAlg.acceptProb_andThen {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (A B : SubcubeAlg m) (p : PMF (Hypergrid m)) :
    (A.andThen B).acceptProb p = A.acceptProb p * B.acceptProb p := by
  have hev := A.eval_bindBool (fun b ↦ if b then B else .ret false) p
  have h := expectPMF_bind (A.eval p) (fun b ↦ (if b then B else SubcubeAlg.ret false).eval p)
    (fun b : Bool ↦ if b = true then (1 : ℝ) else 0)
  have hind (ν : PMF Bool) :
      expectPMF ν (fun b : Bool ↦ if b = true then (1 : ℝ) else 0) = ν.toProbDist true := by
    rw [expectPMF_def, Fintype.sum_bool]; simp
  rw [SubcubeAlg.acceptProb_def, SubcubeAlg.andThen, hev, ← hind, h, expectPMF_def,
    Fintype.sum_bool]
  simp [hind, SubcubeAlg.acceptProb_def, PMF.toProbDist_apply]

lemma SubcubeAlg.rejectProb_andThen_le {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (A B : SubcubeAlg m) (p : PMF (Hypergrid m)) :
    (A.andThen B).rejectProb p ≤ A.rejectProb p + B.rejectProb p := by
  nlinarith [(A.andThen B).acceptProb_add_rejectProb p, A.acceptProb_add_rejectProb p,
    B.acceptProb_add_rejectProb p, A.acceptProb_andThen B p,
    A.rejectProb_nonneg p, B.rejectProb_nonneg p]

lemma SubcubeAlg.le_rejectProb_andThen_left {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (A B : SubcubeAlg m) (p : PMF (Hypergrid m)) :
    A.rejectProb p ≤ (A.andThen B).rejectProb p := by
  nlinarith [(A.andThen B).acceptProb_add_rejectProb p, A.acceptProb_add_rejectProb p,
    A.acceptProb_andThen B p, A.acceptProb_nonneg p, B.acceptProb_le_one p]

lemma SubcubeAlg.le_rejectProb_andThen_right {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (A B : SubcubeAlg m) (p : PMF (Hypergrid m)) :
    B.rejectProb p ≤ (A.andThen B).rejectProb p := by
  nlinarith [(A.andThen B).acceptProb_add_rejectProb p, B.acceptProb_add_rejectProb p,
    A.acceptProb_andThen B p, B.acceptProb_nonneg p, A.acceptProb_le_one p]

/-- Short-circuit loop running `f 0, ..., f (k - 1)` and accepting iff all iterations accept. -/
def SubcubeAlg.allFin {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ} :
    (k : ℕ) → (Fin k → SubcubeAlg m) → SubcubeAlg m
  | 0, _ => .ret true
  | k + 1, f => (f 0).andThen (allFin k (fun i ↦ f i.succ))

lemma SubcubeAlg.queryCost_allFin_le {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] :
    ∀ (k : ℕ) (f : Fin k → SubcubeAlg m),
      (SubcubeAlg.allFin k f).queryCost ≤ ∑ i : Fin k, (f i).queryCost
  | 0, _ => by simp [allFin]
  | k + 1, f => by
    rw [Fin.sum_univ_succ]
    exact ((f 0).queryCost_andThen_le _).trans
      (Nat.add_le_add_left (queryCost_allFin_le k (fun i ↦ f i.succ)) _)

lemma SubcubeAlg.rejectProb_allFin_le {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) :
    ∀ (k : ℕ) (f : Fin k → SubcubeAlg m),
      (SubcubeAlg.allFin k f).rejectProb p ≤ ∑ i : Fin k, (f i).rejectProb p
  | 0, _ => by simp [allFin, SubcubeAlg.rejectProb_def, PMF.toProbDist_apply]
  | k + 1, f => by
    rw [Fin.sum_univ_succ]
    exact ((f 0).rejectProb_andThen_le _ p).trans
      (add_le_add (le_refl _) (rejectProb_allFin_le p k (fun i ↦ f i.succ)))

lemma SubcubeAlg.le_rejectProb_allFin {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) :
    ∀ {k : ℕ} (f : Fin k → SubcubeAlg m) (i : Fin k),
      (f i).rejectProb p ≤ (SubcubeAlg.allFin k f).rejectProb p
  | _ + 1, f, i => by
    refine Fin.cases ((f 0).le_rejectProb_andThen_left _ p) ?_ i
    intro j; exact (le_rejectProb_allFin p (fun t ↦ f t.succ) j).trans
      ((f 0).le_rejectProb_andThen_right _ p)

lemma SubcubeAlg.acceptProb_allFin_const {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (A : SubcubeAlg m) (p : PMF (Hypergrid m)) :
    ∀ K : ℕ, (SubcubeAlg.allFin K (fun _ ↦ A)).acceptProb p = (A.acceptProb p) ^ K
  | 0 => by simp [allFin, acceptProb_def, PMF.toProbDist_apply]
  | K + 1 => by rw [allFin, acceptProb_andThen, acceptProb_allFin_const A p K, pow_succ']

/-- Executing `K` independent sequential runs of `A : SubcubeAlg m`. -/
def SubcubeAlg.seqRuns {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ} (A : SubcubeAlg m) :
    (K : ℕ) → ((Fin K → Bool) → Bool) → SubcubeAlg m
  | 0, decide => .ret (decide Fin.elim0)
  | K + 1, decide => A.bindBool fun b ↦ seqRuns A K (fun bs ↦ decide (Fin.cons b bs))

lemma SubcubeAlg.queryCost_seqRuns_le {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (A : SubcubeAlg m) :
    ∀ (K : ℕ) (decide : (Fin K → Bool) → Bool),
      (SubcubeAlg.seqRuns A K decide).queryCost ≤ K * A.queryCost
  | 0, _ => by simp [seqRuns]
  | K + 1, decide => by
    rw [seqRuns, Nat.succ_mul, Nat.add_comm (K * A.queryCost)]
    exact (A.queryCost_bindBool_le _).trans
      (Nat.add_le_add_left (max_le (queryCost_seqRuns_le A K _) (queryCost_seqRuns_le A K _)) _)

lemma SubcubeAlg.eval_seqRuns {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (A : SubcubeAlg m) (p : PMF (Hypergrid m)) :
    ∀ (K : ℕ) (decide : (Fin K → Bool) → Bool),
      (SubcubeAlg.seqRuns A K decide).eval p = (iidPMF K (A.eval p)).map decide
  | 0, decide => by simp [seqRuns, iidPMF_zero, PMF.pure_map]
  | K + 1, decide => by
    simp only [seqRuns, eval_bindBool, iidPMF_succ, eval_seqRuns A p K, PMF.map_bind]
    refine congrArg ((A.eval p).bind ·) (funext fun b ↦ ?_)
    simp [PMF.map_comp, Function.comp_def]

/-- Odd-run majority vote amplification of `A : SubcubeAlg m`. -/
def SubcubeAlg.majorityVote {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (r : ℕ) (A : SubcubeAlg m) : SubcubeAlg m :=
  SubcubeAlg.seqRuns A (2 * r + 1) (majorityBool r)

lemma SubcubeAlg.majorityVote_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (r : ℕ) (A : SubcubeAlg m) :
    A.majorityVote r = SubcubeAlg.seqRuns A (2 * r + 1) (majorityBool r) := by rfl

lemma SubcubeAlg.queryCost_majorityVote_le {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (r : ℕ) (A : SubcubeAlg m) :
    (A.majorityVote r).queryCost ≤ (2 * r + 1) * A.queryCost :=
  SubcubeAlg.queryCost_seqRuns_le A (2 * r + 1) (majorityBool r)

theorem SubcubeAlg.acceptProb_majorityVote_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (r : ℕ) (A : SubcubeAlg m) (p : PMF (Hypergrid m))
    (hacc : 2 / 3 ≤ A.acceptProb p) :
    1 - Real.exp (-(2 * r + 1 : ℝ) / 18) ≤ (A.majorityVote r).acceptProb p := by
  rw [SubcubeAlg.acceptProb_def] at hacc ⊢
  rw [SubcubeAlg.majorityVote_def, SubcubeAlg.eval_seqRuns]
  exact majorityBool_iidPMF_true_ge r (A.eval p) hacc

theorem SubcubeAlg.rejectProb_majorityVote_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (r : ℕ) (A : SubcubeAlg m) (p : PMF (Hypergrid m))
    (hrej : 2 / 3 ≤ A.rejectProb p) :
    1 - Real.exp (-(2 * r + 1 : ℝ) / 18) ≤ (A.majorityVote r).rejectProb p := by
  rw [SubcubeAlg.rejectProb_def] at hrej ⊢
  rw [SubcubeAlg.majorityVote_def, SubcubeAlg.eval_seqRuns]
  exact majorityBool_iidPMF_false_ge r (A.eval p) hrej

/-- Simulating a 1D sample-access algorithm on coordinate `i₀ ∈ stars ρ` of `condPMF p ρ`. -/
def SubcubeAlg.ofMarginalSampleAlg {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (ρ : Restriction m) (i₀ : ι) (hi₀ : i₀ ∈ stars ρ) :
    SampleAlg (ZMod (m i₀)) → SubcubeAlg m
  | .ret b => .ret b
  | .sample next => .query ρ fun v ↦ ofMarginalSampleAlg ρ i₀ hi₀ (next (v ⟨i₀, hi₀⟩))
  | .coin μ next => .coin μ fun i ↦ ofMarginalSampleAlg ρ i₀ hi₀ (next i)

@[simp]
lemma SubcubeAlg.queryCost_ofMarginalSampleAlg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (ρ : Restriction m) (i₀ : ι) (hi₀ : i₀ ∈ stars ρ)
    (A : SampleAlg (ZMod (m i₀))) :
    (SubcubeAlg.ofMarginalSampleAlg ρ i₀ hi₀ A).queryCost = A.sampleCost := by
  induction A with
  | ret b => simp [ofMarginalSampleAlg]
  | sample next ih =>
    simp only [ofMarginalSampleAlg, queryCost_query, SampleAlg.sampleCost_sample, ih]
    congr 1; apply le_antisymm
    · exact Finset.sup_le fun v _ ↦ Finset.le_sup (f := fun a ↦ (next a).sampleCost) (mem_univ _)
    · refine Finset.sup_le fun a _ ↦ ?_
      let v : Hypergrid (fun j : stars ρ ↦ m j.1) := Function.update (fun _ ↦ 0) ⟨i₀, hi₀⟩ a
      simpa [v] using Finset.le_sup (f := fun w ↦ (next (w ⟨i₀, hi₀⟩)).sampleCost) (mem_univ v)
  | coin μ next ih => simp only [ofMarginalSampleAlg, queryCost_coin, SampleAlg.sampleCost_coin, ih]

@[simp]
lemma SubcubeAlg.eval_ofMarginalSampleAlg {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (ρ : Restriction m) (i₀ : ι) (hi₀ : i₀ ∈ stars ρ)
    (A : SampleAlg (ZMod (m i₀))) (p : PMF (Hypergrid m)) :
    (SubcubeAlg.ofMarginalSampleAlg ρ i₀ hi₀ A).eval p =
      A.eval ((condPMF p ρ).map fun v ↦ v ⟨i₀, hi₀⟩) := by
  induction A with
  | ret b => simp [ofMarginalSampleAlg]
  | sample next ih =>
    simp only [ofMarginalSampleAlg, eval_query, SampleAlg.eval_sample, ih, PMF.bind_map]; rfl
  | coin μ next ih => simp only [ofMarginalSampleAlg, eval_coin, SampleAlg.eval_coin, ih]

/-- Sampling a uniformly random index `k : Fin K` (`K > 0`) inside `SubcubeAlg m` with 0
queries. -/
noncomputable def SubcubeAlg.sampleUniformFin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} (K : ℕ) [NeZero K] (next : Fin K → SubcubeAlg m) : SubcubeAlg m :=
  let e : Fin K ≃ Fin (K - 1 + 1) :=
    finCongr (Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne K))).symm
  .coin ((uniformPMF (Fin K)).map e) fun idx ↦ next (e.symm idx)

lemma SubcubeAlg.queryCost_sampleUniformFin_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (K : ℕ) [NeZero K] (next : Fin K → SubcubeAlg m) :
    (SubcubeAlg.sampleUniformFin K next).queryCost ≤ univ.sup fun k ↦ (next k).queryCost := by
  simp only [sampleUniformFin, queryCost_coin]
  exact Finset.sup_le fun idx _ ↦ Finset.le_sup (f := fun k ↦ (next k).queryCost) (mem_univ _)

lemma SubcubeAlg.eval_sampleUniformFin {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (K : ℕ) [NeZero K] (next : Fin K → SubcubeAlg m)
    (p : PMF (Hypergrid m)) :
    (SubcubeAlg.sampleUniformFin K next).eval p =
      (uniformPMF (Fin K)).bind fun k ↦ (next k).eval p := by
  simp only [sampleUniformFin, eval_coin, PMF.bind_map]; rfl

/-- Sampling a full hypergrid vector `x ~ p` inside `SubcubeAlg m` using 1 query. -/
def SubcubeAlg.sampleFullGrid {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (next : Hypergrid m → SubcubeAlg m) : SubcubeAlg m :=
  .query allStarsRestriction fun v ↦ next (extendRestriction allStarsRestriction v)

lemma SubcubeAlg.queryCost_sampleFullGrid_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (next : Hypergrid m → SubcubeAlg m) :
    (SubcubeAlg.sampleFullGrid next).queryCost ≤ 1 + univ.sup fun x ↦ (next x).queryCost := by
  simp only [sampleFullGrid, queryCost_query]
  exact Nat.add_le_add_left
    (Finset.sup_le fun v _ ↦ Finset.le_sup (f := fun x ↦ (next x).queryCost) (mem_univ _)) 1

lemma SubcubeAlg.eval_sampleFullGrid {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (next : Hypergrid m → SubcubeAlg m) (p : PMF (Hypergrid m)) :
    (SubcubeAlg.sampleFullGrid next).eval p = p.bind fun x ↦ (next x).eval p := by
  rw [sampleFullGrid, eval_query]
  have h := map_extendRestriction_allStarsRestriction p
  calc (condPMF p allStarsRestriction).bind
        (fun v ↦ (next (extendRestriction allStarsRestriction v)).eval p)
      = ((condPMF p allStarsRestriction).map (extendRestriction allStarsRestriction)).bind
          (fun x ↦ (next x).eval p) := by rw [PMF.bind_map]; rfl
    _ = p.bind fun x ↦ (next x).eval p := by rw [h]

end SubcubeAlgCombinators

/-! ### 2. Coordinate prefix conditioning and telescoping TV inequality -/

section PrefixTelescoping

private def prefixFinset {ι : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) (k : ℕ) : Finset ι :=
  univ.filter fun i ↦ (e i).1 < k

private lemma compl_prefixFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin (Fintype.card ι)) (k : ℕ) :
    (prefixFinset e k)ᶜ = univ.filter fun i ↦ k ≤ (e i).1 := by
  ext i; simp [prefixFinset]

private lemma prefixFinset_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin (Fintype.card ι)) {t : ℕ} (ht : t < Fintype.card ι) :
    prefixFinset e (t + 1) = insert (e.symm ⟨t, ht⟩) (prefixFinset e t) := by
  ext i; simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hlt; rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | heq
    · exact Or.inr h
    · exact Or.inl (e.injective (Fin.ext (by simp [heq])))
  · rintro (rfl | hlt) <;> [simp; omega]

/-- Prefix subcube restriction fixing coordinates `< k` under `e : ι ≃ Fin n` to `x` and
leaving coordinates `≥ k` free (`*`). -/
def prefixRestr {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (e : ι ≃ Fin (Fintype.card ι)) (k : Fin (Fintype.card ι)) (x : Hypergrid m) :
    Restriction m :=
  mkRestriction (univ.filter fun i ↦ k.1 ≤ (e i).1) x

lemma prefixRestr_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (e : ι ≃ Fin (Fintype.card ι)) (k : Fin (Fintype.card ι)) (x : Hypergrid m) :
    prefixRestr e k x = mkRestriction (univ.filter fun i ↦ k.1 ≤ (e i).1) x := by rfl

lemma mem_stars_prefixRestr {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    (e : ι ≃ Fin (Fintype.card ι)) (k : Fin (Fintype.card ι)) (x : Hypergrid m) :
    e.symm k ∈ stars (prefixRestr e k x) := by
  rw [prefixRestr_def, stars_mkRestriction]; simp

private lemma tvDistUniform_map_equiv {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (p : PMF α) (φ : α ≃ β) :
    tvDistUniform (p.map φ) = tvDistUniform p := by
  classical
  rw [tvDistUniform_def, tvDistPMF_def, tvDistUniform_def, tvDistPMF_def]
  congr 1; rw [← φ.sum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : (p.map φ).toProbDist (φ a) = p.toProbDist a := by
    rw [toProbDist_map, Finset.sum_eq_single a]
    · intro b hb hba; exfalso; exact hba (φ.injective (Finset.mem_filter.mp hb).2)
    · intro ha; exfalso; exact ha (by simp)
  rw [h1, toProbDist_uniformPMF, toProbDist_uniformPMF, Fintype.card_congr φ]

private lemma tvDistUniform_subsingleton {α : Type*} [Fintype α] [Nonempty α] [Subsingleton α]
    (p : PMF α) : tvDistUniform p = 0 := by
  have heq : p = uniformPMF α := by
    apply (probDistEquivPMF _).symm.injective; ext x
    simp only [probDistEquivPMF_symm_apply]
    have h1 := p.isProbDist_toProbDist.sum_eq_one
    have h2 := (uniformPMF α).isProbDist_toProbDist.sum_eq_one
    rw [Fintype.sum_eq_single x (fun _ h ↦ absurd (Subsingleton.elim _ x) h)] at h1 h2; linarith
  rw [heq, tvDistUniform_uniform]

private lemma map_coord_condPMF_congr {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) {ρ₁ ρ₂ : Restriction m} (hρ : ρ₁ = ρ₂)
    (i₀ : ι) (h₁ : i₀ ∈ stars ρ₁) (h₂ : i₀ ∈ stars ρ₂) :
    (condPMF p ρ₁).map (fun v ↦ v ⟨i₀, h₁⟩) = (condPMF p ρ₂).map (fun v ↦ v ⟨i₀, h₂⟩) := by
  subst hρ; rfl

/-- Projecting the uniform distribution on `Hypergrid m` onto coordinate `i` yields
`uniformPMF (ZMod (m i))`. -/
lemma map_coord_uniformPMF_hypergrid {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (i : ι) :
    (uniformPMF (Hypergrid m)).map (fun x : Hypergrid m ↦ x i) = uniformPMF (ZMod (m i)) := by
  apply (probDistEquivPMF _).symm.injective; ext a
  simp only [probDistEquivPMF_symm_apply]
  have h := coordMarginal_uniform (m := m) i a
  rw [coordMarginal_def] at h; rw [h, toProbDist_uniformPMF, ZMod.card]

private noncomputable def fiberRestr {ι : Type*} [DecidableEq ι] {m : ι → ℕ}
    (S : Finset ι) (u : Hypergrid (fun j : S ↦ m j.1)) : Restriction m :=
  fun i ↦ if h : i ∈ S then some (u ⟨i, h⟩) else none

private lemma tvDistUniform_projPMF_insert_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (S : Finset ι)
    {i₀ : ι} (hi₀ : i₀ ∉ S) :
    tvDistUniform (projPMF (insert i₀ S) p) ≤
      tvDistUniform (projPMF S p) +
        expectPMF p fun x ↦
          tvDistUniform ((condPMF p (mkRestriction Sᶜ x)).map
            fun v ↦ v ⟨i₀, by simp [hi₀]⟩) := by
  let T := insert i₀ S
  let eSplit : Hypergrid (fun j : S ↦ m j.1) × ZMod (m i₀) ≃ Hypergrid (fun j : T ↦ m j.1) :=
    { toFun := fun ua j ↦ if h : j.1 = i₀ then cast (congrArg (fun k ↦ ZMod (m k)) h.symm) ua.2
        else ua.1 ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩
      invFun := fun w ↦ (fun j ↦ w ⟨j.1, Finset.mem_insert_of_mem j.2⟩,
        w ⟨i₀, Finset.mem_insert_self i₀ S⟩)
      left_inv := fun ⟨u, a⟩ ↦ by
        ext j
        · have hne : j.1 ≠ i₀ := fun h ↦ hi₀ (h ▸ j.2)
          simp [hne]
        · simp
      right_inv := fun w ↦ by
        ext ⟨jval, hjT⟩
        by_cases hj : jval = i₀
        · subst hj; simp
        · simp [hj] }
  have hi₀_stars (u : Hypergrid (fun j : S ↦ m j.1)) : i₀ ∈ stars (fiberRestr S u) := by
    simp [fiberRestr, hi₀]
  let q_u (u : Hypergrid (fun j : S ↦ m j.1)) : PMF (ZMod (m i₀)) :=
    (condPMF p (fiberRestr S u)).map fun v ↦ v ⟨i₀, hi₀_stars u⟩
  have hS_mass (u : Hypergrid (fun j : S ↦ m j.1)) :
      (projPMF S p).toProbDist u = subgridMass p (fiberRestr S u) := by
    rw [toProbDist_projPMF, subgridMass_def]; symm
    refine Finset.sum_bij (fun v _ ↦ extendRestriction (fiberRestr S u) v) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro v _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; ext ⟨j, hj⟩
      exact extendRestriction_eq_some _ v (by simp [fiberRestr, hj])
    · exact fun _ _ _ _ h ↦ extendRestriction_injective _ h
    · intro x hx; rw [Finset.mem_filter] at hx
      refine ⟨fun j ↦ x j.1, mem_univ _, extendRestriction_proj ?_⟩
      rw [matchesRestriction_iff]; intro j a ha
      have ha' : (if h : j ∈ S then some (u ⟨j, h⟩) else none) = some a := ha
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceDIte, Option.some.injEq] at ha'; rw [← ha']
        exact congrFun hx.2 ⟨j, hj⟩
      · simp [hj] at ha'
  have hT_fact (u : Hypergrid (fun j : S ↦ m j.1)) (a : ZMod (m i₀)) :
      (projPMF T p).toProbDist (eSplit (u, a)) =
        (projPMF S p).toProbDist u * (q_u u).toProbDist a := by
    have hnum_eq : (projPMF T p).toProbDist (eSplit (u, a)) =
        ∑ v ∈ univ.filter (fun v : Hypergrid (fun j : stars (fiberRestr S u) ↦ m j.1) ↦
          v ⟨i₀, hi₀_stars u⟩ = a), p.toProbDist (extendRestriction (fiberRestr S u) v) := by
      rw [toProbDist_projPMF]; symm
      refine Finset.sum_bij (fun v _ ↦ extendRestriction (fiberRestr S u) v) ?_ ?_ ?_
        (fun _ _ ↦ rfl)
      · intro v hv; rw [Finset.mem_filter] at hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; ext ⟨j, hjT⟩
        by_cases hj : j = i₀
        · subst hj
          have he : eSplit (u, a) ⟨j, hjT⟩ = a := by dsimp [eSplit]; simp
          rw [he, extendRestriction_mem_stars _ v ⟨j, hi₀_stars u⟩, hv.2]
        · have hjS : j ∈ S := (Finset.mem_insert.mp hjT).resolve_left hj
          have he : eSplit (u, a) ⟨j, hjT⟩ = u ⟨j, hjS⟩ := by dsimp [eSplit]; simp [hj]
          rw [he]; exact extendRestriction_eq_some _ v (by simp [fiberRestr, hjS])
      · exact fun _ _ _ _ h ↦ extendRestriction_injective _ h
      · intro x hx; rw [Finset.mem_filter] at hx
        refine ⟨fun j ↦ x j.1, Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩, extendRestriction_proj ?_⟩
        · have h1 := congrFun hx.2 ⟨i₀, Finset.mem_insert_self i₀ S⟩
          have he : eSplit (u, a) ⟨i₀, Finset.mem_insert_self i₀ S⟩ = a := by dsimp [eSplit]; simp
          rwa [he] at h1
        · rw [matchesRestriction_iff]; intro j b hb
          have hb' : (if h : j ∈ S then some (u ⟨j, h⟩) else none) = some b := hb
          by_cases hj : j ∈ S
          · simp only [hj, ↓reduceDIte, Option.some.injEq] at hb'
            have h1 := congrFun hx.2 ⟨j, Finset.mem_insert_of_mem hj⟩
            have hne : j ≠ i₀ := fun h ↦ hi₀ (h ▸ hj)
            have he : eSplit (u, a) ⟨j, Finset.mem_insert_of_mem hj⟩ = u ⟨j, hj⟩ := by
              dsimp [eSplit]; simp [hne]
            rw [he] at h1; exact h1.trans hb'
          · simp [hj] at hb'
    rw [hS_mass u]
    by_cases h0 : subgridMass p (fiberRestr S u) = 0
    · rw [h0, zero_mul, hnum_eq]; refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [subgridMass_def] at h0
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ p.toProbDist_nonneg _)).mp h0 v
        (mem_univ _)
    · have hpos : 0 < subgridMass p (fiberRestr S u) :=
        lt_of_le_of_ne (subgridMass_nonneg _ _) (Ne.symm h0)
      dsimp only [q_u]; rw [hnum_eq, toProbDist_map]
      simp_rw [toProbDist_condPMF_of_pos p hpos]; rw [← Finset.sum_div, mul_div_cancel₀ _ h0]
  let US := uniformPMF (Hypergrid (fun j : S ↦ m j.1))
  let Ui := uniformPMF (ZMod (m i₀))
  let UT := uniformPMF (Hypergrid (fun j : T ↦ m j.1))
  have hUT_fact (u : Hypergrid (fun j : S ↦ m j.1)) (a : ZMod (m i₀)) :
      UT.toProbDist (eSplit (u, a)) = US.toProbDist u * Ui.toProbDist a := by
    rw [toProbDist_uniformPMF, toProbDist_uniformPMF, toProbDist_uniformPMF,
      ← Fintype.card_congr eSplit, Fintype.card_prod, Nat.cast_mul, mul_inv]
  have hbound :
      ∑ w : Hypergrid (fun j : T ↦ m j.1), |(projPMF T p).toProbDist w - UT.toProbDist w| ≤
        ∑ u : Hypergrid (fun j : S ↦ m j.1), (|(projPMF S p).toProbDist u - US.toProbDist u| +
          (projPMF S p).toProbDist u *
            ∑ a : ZMod (m i₀), |(q_u u).toProbDist a - Ui.toProbDist a|) := by
    rw [← eSplit.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hp_nn := (projPMF S p).toProbDist_nonneg u
    calc ∑ a : ZMod (m i₀),
          |(projPMF T p).toProbDist (eSplit (u, a)) - UT.toProbDist (eSplit (u, a))|
        ≤ ∑ a : ZMod (m i₀), (|(projPMF S p).toProbDist u - US.toProbDist u| * Ui.toProbDist a +
            (projPMF S p).toProbDist u * |(q_u u).toProbDist a - Ui.toProbDist a|) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [hT_fact, hUT_fact]
          have hsp : (projPMF S p).toProbDist u * (q_u u).toProbDist a -
                US.toProbDist u * Ui.toProbDist a =
              ((projPMF S p).toProbDist u - US.toProbDist u) * Ui.toProbDist a +
                (projPMF S p).toProbDist u * ((q_u u).toProbDist a - Ui.toProbDist a) := by ring
          rw [hsp]
          exact (abs_add_le _ _).trans_eq (by
            rw [abs_mul, abs_of_nonneg (Ui.toProbDist_nonneg a), abs_mul, abs_of_nonneg hp_nn])
      _ = |(projPMF S p).toProbDist u - US.toProbDist u| + (projPMF S p).toProbDist u *
            ∑ a : ZMod (m i₀), |(q_u u).toProbDist a - Ui.toProbDist a| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Ui.isProbDist_toProbDist.sum_eq_one, mul_one]
  have h12 : tvDistUniform (projPMF T p) ≤
      tvDistUniform (projPMF S p) + expectPMF (projPMF S p) (fun u ↦ tvDistUniform (q_u u)) := by
    rw [tvDistUniform_def, tvDistPMF_def, tvDistUniform_def, tvDistPMF_def, expectPMF_def]
    refine (mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
    rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [tvDistUniform_def, tvDistPMF_def]; ring
  have hexp : expectPMF (projPMF S p) (fun u ↦ tvDistUniform (q_u u)) =
      expectPMF p fun x ↦
        tvDistUniform ((condPMF p (mkRestriction Sᶜ x)).map fun v ↦ v ⟨i₀, by simp [hi₀]⟩) := by
    rw [projPMF_def, expectPMF_map, expectPMF_def, expectPMF_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hr : fiberRestr S (fun j : S ↦ x j.1) = mkRestriction Sᶜ x := by
      ext i; by_cases hi : i ∈ S <;> simp [fiberRestr, mkRestriction_apply, hi]
    congr 2; exact map_coord_condPMF_congr p hr i₀ _ _
  linarith

/-- Exact telescoping prefix-conditioning total variation bound over hypergrid coordinates. -/
theorem tvDistUniform_le_sum_prefix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (e : ι ≃ Fin (Fintype.card ι)) (p : PMF (Hypergrid m)) :
    tvDistUniform p ≤
      ∑ k : Fin (Fintype.card ι),
        expectPMF p fun x ↦
          tvDistUniform ((condPMF p (prefixRestr e k x)).map
            fun v ↦ v ⟨e.symm k, mem_stars_prefixRestr e k x⟩) := by
  have hstep : ∀ t : ℕ, (ht : t ≤ Fintype.card ι) →
      tvDistUniform (projPMF (prefixFinset e t) p) ≤
        ∑ k : Fin t,
          expectPMF p fun x ↦
            tvDistUniform ((condPMF p (prefixRestr e ⟨k.1, lt_of_lt_of_le k.2 ht⟩ x)).map
              fun v ↦ v ⟨e.symm ⟨k.1, lt_of_lt_of_le k.2 ht⟩,
                mem_stars_prefixRestr e ⟨k.1, lt_of_lt_of_le k.2 ht⟩ x⟩) := by
    intro t; induction t with
    | zero =>
      intro _; simp only [Finset.univ_eq_empty, Finset.sum_empty]
      have h0 : prefixFinset e 0 = ∅ := by ext i; simp [prefixFinset]
      have _ : Subsingleton (Hypergrid (fun i : prefixFinset e 0 ↦ m i.1)) :=
        ⟨fun u v ↦ by ext ⟨i, hi⟩; rw [h0] at hi; simp at hi⟩
      rw [tvDistUniform_subsingleton]
    | succ t ih =>
      intro ht; have ht_lt : t < Fintype.card ι := Nat.lt_of_succ_le ht
      have hih := ih (Nat.le_of_lt ht_lt); let i₀ := e.symm ⟨t, ht_lt⟩
      have hi₀ : i₀ ∉ prefixFinset e t := by simp [prefixFinset, i₀]
      have hins := tvDistUniform_projPMF_insert_le p (prefixFinset e t) hi₀
      rw [← prefixFinset_succ e ht_lt] at hins
      have hterm :
          (expectPMF p fun x ↦
            tvDistUniform ((condPMF p (mkRestriction (prefixFinset e t)ᶜ x)).map
              fun v ↦ v ⟨i₀, by simp [hi₀]⟩)) =
            expectPMF p fun x ↦
              tvDistUniform ((condPMF p (prefixRestr e ⟨t, ht_lt⟩ x)).map
                fun v ↦ v ⟨e.symm ⟨t, ht_lt⟩, mem_stars_prefixRestr e ⟨t, ht_lt⟩ x⟩) := by
        simp only [expectPMF_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hrestr : mkRestriction (prefixFinset e t)ᶜ x = prefixRestr e ⟨t, ht_lt⟩ x := by
          rw [prefixRestr_def, compl_prefixFinset]
        congr 2; exact map_coord_condPMF_congr p hrestr i₀ _ _
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; linarith
  have hfinal := hstep (Fintype.card ι) (le_refl _)
  have hcard : prefixFinset e (Fintype.card ι) = univ := by ext i; simp [prefixFinset]
  let φ : Hypergrid (fun i : prefixFinset e (Fintype.card ι) ↦ m i.1) ≃ Hypergrid m :=
    { toFun := fun u i ↦ u ⟨i, by rw [hcard]; exact mem_univ i⟩
      invFun := fun x i ↦ x i.1
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have hmap : (projPMF (prefixFinset e (Fintype.card ι)) p).map φ = p := by
    rw [projPMF_def, PMF.map_comp]; exact p.map_id.symm ▸ rfl
  rw [← tvDistUniform_map_equiv _ φ, hmap] at hfinal
  exact hfinal.trans_eq (Finset.sum_congr rfl fun k _ ↦ by simp)

end PrefixTelescoping

end Papers.arxiv_2302_09013
