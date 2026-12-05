module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Emek, Yuval Gil, Maciej Pacut, Stefan
   Schmid, "Online Algorithms with Randomly Infused Advice", arXiv:2302.05366,
   https://arxiv.org/abs/2302.05366. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Expect
public import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Algorithms with Randomly Infused Advice (RIA): Core Model

This module formalizes Section 2 (`sec:model`, `sec:randomly-infused-advice`, and
`ssec:randomness-oblivious`) of Yuval Emek, Yuval Gil, Maciej Pacut, and Stefan Schmid,
*Online Algorithms with Randomly Infused Advice* (`arXiv:2302.05366`):

* Request-answer minimization games (`RAGame`) with extended nonnegative cost function
  `cost : List Req → List Ans → ℝ≥0∞` and offline optimum `optCost`.
* Randomness-oblivious online algorithms with Randomly Infused Advice (RIA) in both:
  1. the literal finite bit-buffer form (`BitBufferRIAAlg`, `BitBufferOracle`) where round `i`
     reads a length-`L` bit string `Fin L → Bool` drawn uniformly with probability `1 - α` or
     replaced by the omniscient oracle's advice with probability `α`; and
  2. the general discrete distribution (`PMF`) randomness-oblivious form (`PMFRIAAlg`,
     `PMFOracle`), into which every `BitBufferRIAAlg` canonically embeds (`BitBufferRIAAlg.toPMF`,
     `BitBufferOracle.toPMF`).
* Competitive ratio predicates (`IsCompetitive`, `IsStrictlyCompetitive`) against an oblivious
  adversary, together with expectation-splitting lemmas for Bernoulli mixtures and step-additive
  cost functions.
-/

open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2302_05366

open Cslib.Probability.PMF

/-! ### Request-answer minimization games -/

/-- A request-answer minimization game (Section 2.1 of `arXiv:2302.05366`): a request type `Req`,
an answer type `Ans`, and a cost function `cost : List Req → List Ans → ℝ≥0∞` assigning extended
nonnegative cost (`⊤` for infeasible solutions) to each request-answer pair. -/
structure RAGame where
  /-- Type of individual online requests. -/
  Req : Type
  /-- Type of individual irrevocable answers. -/
  Ans : Type
  /-- Total cost of serving a request sequence with an answer sequence (`⊤` for infeasible). -/
  cost : List Req → List Ans → ℝ≥0∞

namespace RAGame

/-- Optimal offline cost `OPT(σ) = inf_{|λ| = |σ|} cost(σ, λ)` for request sequence `σ`. -/
noncomputable def optCost (G : RAGame) (σ : List G.Req) : ℝ≥0∞ :=
  ⨅ (ans : List G.Ans) (_ : ans.length = σ.length), G.cost σ ans

/-- Any answer sequence of matching length upper-bounds the offline optimum `optCost`. -/
theorem optCost_le (G : RAGame) {σ : List G.Req} {ans : List G.Ans}
    (hlen : ans.length = σ.length) : G.optCost σ ≤ G.cost σ ans :=
  iInf₂_le ans hlen

/-- A lower bound valid for every matching-length answer sequence lower-bounds `optCost`. -/
theorem le_optCost (G : RAGame) {σ : List G.Req} {c : ℝ≥0∞}
    (h : ∀ ans : List G.Ans, ans.length = σ.length → c ≤ G.cost σ ans) :
    c ≤ G.optCost σ :=
  le_iInf₂ h

/-- Upper-bounding `x` by `c * G.cost σ ans` for every length-matched `ans` bounds `x` by
`c * G.optCost σ` (for `0 < c < ⊤`). -/
theorem le_mul_optCost (G : RAGame) {c x : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    {σ : List G.Req} (h : ∀ ans : List G.Ans, ans.length = σ.length → x ≤ c * G.cost σ ans) :
    x ≤ c * G.optCost σ := by
  have hdiv : x / c ≤ G.optCost σ := G.le_optCost fun ans hlen => by
    calc x / c ≤ (c * G.cost σ ans) / c := ENNReal.div_le_div_right (h ans hlen) c
      _ = G.cost σ ans := by rw [mul_comm, ENNReal.mul_div_cancel_right hc0 hctop]
  calc x = c * (x / c) := by rw [mul_comm, ENNReal.div_mul_cancel hc0 hctop]
    _ ≤ c * G.optCost σ := mul_le_mul_right hdiv c

end RAGame

/-! ### Bernoulli infusion mixtures -/

/-- Bernoulli mixture selecting `p` with probability `α` and `q` with probability `1 - α`,
modeling one round of Randomly Infused Advice with infusion parameter `0 ≤ α ≤ 1`. -/
noncomputable def mixPMF {β : Type*} (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (p q : PMF β) : PMF β :=
  ⟨fun x => ENNReal.ofReal α * p x + ENNReal.ofReal (1 - α) * q x, by
    have htsum : (∑' x, (ENNReal.ofReal α * p x + ENNReal.ofReal (1 - α) * q x)) = 1 := by
      rw [tsum_add, ENNReal.tsum_mul_left,
        ENNReal.tsum_mul_left, p.tsum_coe, q.tsum_coe, mul_one, mul_one,
        ← ENNReal.ofReal_add hα0 (by linarith)]
      norm_num
    rw [← htsum]
    exact CompleteLattice.summable.hasSum⟩

/-- Pointwise mass formula for `mixPMF`. -/
theorem mixPMF_apply {β : Type*} (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (p q : PMF β) (x : β) :
    mixPMF α hα0 hα1 p q x =
      ENNReal.ofReal α * p x + ENNReal.ofReal (1 - α) * q x := by
  rfl

/-- Expectation of a nonnegative observable under `mixPMF` splits as a convex combination. -/
theorem tsum_mixPMF_mul {β : Type*} (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (p q : PMF β) (f : β → ℝ≥0∞) :
    (∑' x, mixPMF α hα0 hα1 p q x * f x) =
      ENNReal.ofReal α * (∑' x, p x * f x) +
        ENNReal.ofReal (1 - α) * (∑' x, q x * f x) := by
  simp only [mixPMF_apply, add_mul, mul_assoc]
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]

/-- Mixing a distribution with itself yields the same distribution. -/
@[simp]
theorem mixPMF_self {β : Type*} (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (p : PMF β) :
    mixPMF α hα0 hα1 p p = p := by
  ext x
  rw [mixPMF_apply, ← add_mul, ← ENNReal.ofReal_add hα0 (by linarith)]
  norm_num

/-- At `α = 0`, `mixPMF` reduces to the unaugmented distribution `q`. -/
@[simp]
theorem mixPMF_zero {β : Type*} (p q : PMF β) :
    mixPMF 0 le_rfl zero_le_one p q = q := by
  ext x
  simp [mixPMF_apply]

/-- At `α = 1`, `mixPMF` reduces to the oracle distribution `p`. -/
@[simp]
theorem mixPMF_one {β : Type*} (p q : PMF β) :
    mixPMF 1 zero_le_one le_rfl p q = p := by
  ext x
  simp [mixPMF_apply]

/-- Support membership characterization for `mixPMF`. -/
theorem mem_support_mixPMF_iff {β : Type*} (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (p q : PMF β) (x : β) :
    x ∈ (mixPMF α hα0 hα1 p q).support ↔
      (α ≠ 0 ∧ x ∈ p.support) ∨ (α ≠ 1 ∧ x ∈ q.support) := by
  simp only [PMF.mem_support_iff, mixPMF_apply, ne_eq, add_eq_zero, mul_eq_zero, not_and_or,
    not_or, ENNReal.ofReal_eq_zero]
  constructor
  · rintro (⟨hαp, hp⟩ | ⟨hαq, hq⟩)
    · exact Or.inl ⟨by linarith, hp⟩
    · exact Or.inr ⟨by linarith, hq⟩
  · rintro (⟨hα, hp⟩ | ⟨hα, hq⟩)
    · exact Or.inl ⟨by linarith [lt_of_le_of_ne hα0 (Ne.symm hα)], hp⟩
    · exact Or.inr ⟨by linarith [lt_of_le_of_ne hα1 hα], hq⟩

/-- Every element in the support of `mixPMF` belongs to `p.support ∪ q.support`. -/
theorem mem_support_mixPMF_subset {β : Type*} {α : ℝ} {hα0 : 0 ≤ α} {hα1 : α ≤ 1}
    {p q : PMF β} {x : β} (hx : x ∈ (mixPMF α hα0 hα1 p q).support) :
    x ∈ p.support ∨ x ∈ q.support := by
  rcases (mem_support_mixPMF_iff α hα0 hα1 p q x).mp hx with ⟨_, hp⟩ | ⟨_, hq⟩
  · exact Or.inl hp
  · exact Or.inr hq

/-- If `f x ≤ B` for every `x ∈ p.support`, then `∑' x, p x * f x ≤ B`. -/
theorem tsum_pmf_mul_le_of_support {β : Type*} (p : PMF β) {f : β → ℝ≥0∞} {B : ℝ≥0∞}
    (h : ∀ x ∈ p.support, f x ≤ B) : (∑' x, p x * f x) ≤ B := by
  calc (∑' x, p x * f x)
      ≤ ∑' x, p x * B := by
        refine tsum_le_tsum (fun x => ?_)
        by_cases hx : x ∈ p.support
        · exact mul_le_mul_right (h x hx) (p x)
        · have h0 : p x = 0 := by simpa [PMF.mem_support_iff] using hx
          simp [h0]
    _ = (∑' x, p x) * B := ENNReal.tsum_mul_right
    _ = B := by rw [p.tsum_coe, one_mul]

/-- If `B ≤ f x` for every `x ∈ p.support`, then `B ≤ ∑' x, p x * f x`. -/
theorem le_tsum_pmf_mul_of_support {β : Type*} (p : PMF β) {f : β → ℝ≥0∞} {B : ℝ≥0∞}
    (h : ∀ x ∈ p.support, B ≤ f x) : B ≤ ∑' x, p x * f x := by
  calc B = (∑' x, p x) * B := by rw [p.tsum_coe, one_mul]
    _ = ∑' x, p x * B := ENNReal.tsum_mul_right.symm
    _ ≤ ∑' x, p x * f x := by
        refine tsum_le_tsum (fun x => ?_)
        by_cases hx : x ∈ p.support
        · exact mul_le_mul_right (h x hx) (p x)
        · have h0 : p x = 0 := by simpa [PMF.mem_support_iff] using hx
          simp [h0]

/-- Expected value of a constant under any `PMF`. -/
@[simp]
theorem tsum_pmf_mul_const {β : Type*} (p : PMF β) (c : ℝ≥0∞) :
    (∑' x, p x * c) = c := by
  rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

/-- Monotonicity of expectation under a `PMF` over its support. -/
theorem tsum_pmf_mul_le_tsum_of_support {β : Type*} (p : PMF β) {f g : β → ℝ≥0∞}
    (h : ∀ x ∈ p.support, f x ≤ g x) :
    (∑' x, p x * f x) ≤ ∑' x, p x * g x := by
  refine tsum_le_tsum (fun x => ?_)
  by_cases hx : x ∈ p.support
  · exact mul_le_mul_right (h x hx) (p x)
  · have h0 : p x = 0 := by simpa [PMF.mem_support_iff] using hx
    simp [h0]

/-! ### Randomness-oblivious online algorithms with RIA -/

/-- A randomness-oblivious online algorithm in the general `PMF` model (Sections 2–6 of
`arXiv:2302.05366`): in round `i`, `randStep` computes a distribution over answers from past
requests `r₁..r_{i-1}`, the current request `r_i`, and past answers `a₁..a_{i-1}` only. -/
structure PMFRIAAlg (Req Ans : Type) where
  /-- Randomized online transition seeing past requests, current request, and past answers. -/
  randStep : List Req → Req → List Ans → PMF Ans

/-- An omniscient oracle for a `PMFRIAAlg` (Sections 2.2, 3–6): given the full request sequence
decomposed at the current round as `(pastReqs, cur, futReqs)` (so `σ = pastReqs ++ cur :: futReqs`)
and past answers `a₁..a_{i-1}`, outputs an advice answer distribution. -/
structure PMFOracle (Req Ans : Type) where
  /-- Advice distribution for the current round given full sequence and past answers. -/
  oracleStep : List Req → Req → List Req → List Ans → PMF Ans

/-- A literal finite-bit-buffer randomness-oblivious online algorithm (Sections 2.1 & 2.3 of
`arXiv:2302.05366`): reads a length-`bufLen` bit string `Fin bufLen → Bool` in each round,
together with past requests, current request, and past answers only. -/
structure BitBufferRIAAlg (Req Ans : Type) where
  /-- Length `L` of the per-round random/advice bit buffer `{0, 1}^L`. -/
  bufLen : ℕ
  /-- Deterministic round map consuming past requests, current request, past answers, and
  current buffer `Fin bufLen → Bool`. -/
  step : List Req → Req → List Ans → (Fin bufLen → Bool) → Ans

/-- An omniscient bit-buffer oracle (Section 2.2 of `arXiv:2302.05366`): given the full request
sequence decomposed as `(pastReqs, cur, futReqs)` and past answers, outputs an advice bit string
in `{0, 1}^L`. -/
structure BitBufferOracle (Req Ans : Type) (L : ℕ) where
  /-- Advice bit string `O_{σ, i}(a₁, ..., a_{i-1}) ∈ {0, 1}^L`. -/
  advice : List Req → Req → List Req → List Ans → (Fin L → Bool)

/-- Canonical embedding of a finite-bit-buffer algorithm into `PMFRIAAlg`, drawing the buffer
uniformly at random from `{0, 1}^L`. -/
noncomputable def BitBufferRIAAlg.toPMF {Req Ans : Type}
    (A : BitBufferRIAAlg Req Ans) : PMFRIAAlg Req Ans where
  randStep pastReqs r pastAns :=
    (uniformOfFintype (Fin A.bufLen → Bool)).map (A.step pastReqs r pastAns)

/-- Canonical embedding of a finite-bit-buffer oracle for `A` into `PMFOracle`, substituting the
oracle's advice bit string directly into `A.step`. -/
noncomputable def BitBufferOracle.toPMF {Req Ans : Type}
    (A : BitBufferRIAAlg Req Ans) (O : BitBufferOracle Req Ans A.bufLen) :
    PMFOracle Req Ans where
  oracleStep pastReqs cur futReqs pastAns :=
    PMF.pure (A.step pastReqs cur pastAns (O.advice pastReqs cur futReqs pastAns))

/-- Unfolding lemma for `BitBufferRIAAlg.toPMF.randStep`. -/
theorem BitBufferRIAAlg.toPMF_randStep {Req Ans : Type} (A : BitBufferRIAAlg Req Ans)
    (pastReqs : List Req) (r : Req) (pastAns : List Ans) :
    A.toPMF.randStep pastReqs r pastAns =
      (uniformOfFintype (Fin A.bufLen → Bool)).map (A.step pastReqs r pastAns) := by
  rfl

/-- Unfolding lemma for `(BitBufferOracle.toPMF A O).oracleStep`. -/
theorem BitBufferOracle.toPMF_oracleStep {Req Ans : Type} (A : BitBufferRIAAlg Req Ans)
    (O : BitBufferOracle Req Ans A.bufLen)
    (pastReqs : List Req) (cur : Req) (futReqs : List Req) (pastAns : List Ans) :
    (O.toPMF A).oracleStep pastReqs cur futReqs pastAns =
      PMF.pure (A.step pastReqs cur pastAns (O.advice pastReqs cur futReqs pastAns)) := by
  rfl

/-- Support characterization for `BitBufferRIAAlg.toPMF.randStep`: an answer is supported iff it is
produced by `A.step` on some bit buffer `buf : Fin A.bufLen → Bool`. -/
theorem BitBufferRIAAlg.mem_support_toPMF_randStep {Req Ans : Type} (A : BitBufferRIAAlg Req Ans)
    (pastReqs : List Req) (r : Req) (pastAns : List Ans) (a : Ans) :
    a ∈ (A.toPMF.randStep pastReqs r pastAns).support ↔
      ∃ buf : Fin A.bufLen → Bool, A.step pastReqs r pastAns buf = a := by
  rw [toPMF_randStep, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨buf, _, h⟩; exact ⟨buf, h⟩
  · rintro ⟨buf, h⟩; exact ⟨buf, by simp [uniformOfFintype], h⟩

/-- Expectation over `BitBufferRIAAlg.toPMF.randStep` equals the uniform average over all
`2 ^ A.bufLen` bit buffers. -/
theorem BitBufferRIAAlg.tsum_toPMF_randStep_mul {Req Ans : Type} (A : BitBufferRIAAlg Req Ans)
    (pastReqs : List Req) (r : Req) (pastAns : List Ans) (f : Ans → ℝ≥0∞) :
    (∑' a, A.toPMF.randStep pastReqs r pastAns a * f a) =
      ((2 ^ A.bufLen : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ buf : Fin A.bufLen → Bool, f (A.step pastReqs r pastAns buf) := by
  rw [toPMF_randStep]
  have hmap : ∀ (μ : PMF (Fin A.bufLen → Bool)) (g : (Fin A.bufLen → Bool) → Ans),
      (∑' a, (μ.map g) a * f a) = ∑' buf, μ buf * f (g buf) := by
    intro μ g
    rw [PMF.map]
    simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
    rw [tsum_comm]
    refine tsum_congr fun buf => ?_
    rw [ENNReal.tsum_mul_left]
    congr 1
    rw [tsum_eq_single (g buf) (fun b hb => by simp [PMF.pure_apply, hb])]
    simp [PMF.pure_apply]
  rw [hmap, tsum_fintype]
  have hcard : Fintype.card (Fin A.bufLen → Bool) = 2 ^ A.bufLen := by simp
  simp only [uniformOfFintype_apply, hcard, ← Finset.mul_sum]

/-- Distribution over complete answer trajectories produced by running `A` with oracle `O` and
infusion parameter `α ∈ [0, 1]` from prefix `(pastReqs, pastAns)` on remaining requests
`remReqs`. -/
noncomputable def runFrom {Req Ans : Type} (A : PMFRIAAlg Req Ans) (O : PMFOracle Req Ans)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    List Req → List Req → List Ans → PMF (List Ans)
  | _, [], pastAns => PMF.pure pastAns
  | pastReqs, r :: rs, pastAns =>
      (mixPMF α hα0 hα1 (O.oracleStep pastReqs r rs pastAns)
        (A.randStep pastReqs r pastAns)).bind fun a =>
        runFrom A O α hα0 hα1 (pastReqs ++ [r]) rs (pastAns ++ [a])

/-- Distribution over answer sequences produced by `A` with oracle `O` and infusion parameter
`α ∈ [0, 1]` on full request sequence `σ`. -/
noncomputable def runDist {Req Ans : Type} (A : PMFRIAAlg Req Ans) (O : PMFOracle Req Ans)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (σ : List Req) : PMF (List Ans) :=
  runFrom A O α hα0 hα1 [] σ []

/-- Unfolding lemma for `runDist` in terms of `runFrom`. -/
theorem runDist_eq_runFrom {Req Ans : Type} (A : PMFRIAAlg Req Ans) (O : PMFOracle Req Ans)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (σ : List Req) :
    runDist A O α hα0 hα1 σ = runFrom A O α hα0 hα1 [] σ [] := by
  rfl

@[simp]
theorem runFrom_nil {Req Ans : Type} (A : PMFRIAAlg Req Ans) (O : PMFOracle Req Ans)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (pastReqs : List Req) (pastAns : List Ans) :
    runFrom A O α hα0 hα1 pastReqs [] pastAns = PMF.pure pastAns := by
  rfl

@[simp]
theorem runFrom_cons {Req Ans : Type} (A : PMFRIAAlg Req Ans) (O : PMFOracle Req Ans)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (pastReqs : List Req) (r : Req) (rs : List Req) (pastAns : List Ans) :
    runFrom A O α hα0 hα1 pastReqs (r :: rs) pastAns =
      (mixPMF α hα0 hα1 (O.oracleStep pastReqs r rs pastAns)
        (A.randStep pastReqs r pastAns)).bind fun a =>
        runFrom A O α hα0 hα1 (pastReqs ++ [r]) rs (pastAns ++ [a]) := by
  rfl

/-- Every answer trajectory in the support of `runFrom` has length `pastAns.length + remReqs.length`
and extends `pastAns`. -/
theorem length_mem_support_runFrom {Req Ans : Type} (A : PMFRIAAlg Req Ans)
    (O : PMFOracle Req Ans) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (pastReqs remReqs : List Req) (pastAns ans : List Ans)
    (h : ans ∈ (runFrom A O α hα0 hα1 pastReqs remReqs pastAns).support) :
    ans.length = pastAns.length + remReqs.length ∧ pastAns <+: ans := by
  induction remReqs generalizing pastReqs pastAns with
  | nil =>
    simp only [runFrom_nil, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h
    exact ⟨by simp, List.prefix_refl _⟩
  | cons r rs ih =>
    simp only [runFrom_cons, PMF.mem_support_bind_iff] at h
    rcases h with ⟨a, _, hrest⟩
    obtain ⟨hlen, hpref⟩ := ih (pastReqs ++ [r]) (pastAns ++ [a]) hrest
    refine ⟨by simp [hlen]; omega, (List.prefix_append pastAns [a]).trans hpref⟩

/-- Every answer sequence in the support of `runDist` has the same length as `σ`. -/
theorem length_mem_support_runDist {Req Ans : Type} (A : PMFRIAAlg Req Ans)
    (O : PMFOracle Req Ans) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (σ : List Req) {ans : List Ans}
    (h : ans ∈ (runDist A O α hα0 hα1 σ).support) :
    ans.length = σ.length := by
  have hlen := (length_mem_support_runFrom A O α hα0 hα1 [] σ [] ans h).1
  simpa using hlen

/-- Expected cost `E[ALG(σ)]` of `A` with oracle `O` and infusion parameter `α` on `σ` in game
`G`. -/
noncomputable def expectedCost (G : RAGame) (A : PMFRIAAlg G.Req G.Ans)
    (O : PMFOracle G.Req G.Ans) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (σ : List G.Req) : ℝ≥0∞ :=
  ∑' ans, runDist A O α hα0 hα1 σ ans * G.cost σ ans

/-- Unfolding lemma for `expectedCost` as a `tsum` over answer trajectories. -/
theorem expectedCost_eq_tsum (G : RAGame) (A : PMFRIAAlg G.Req G.Ans)
    (O : PMFOracle G.Req G.Ans) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (σ : List G.Req) :
    expectedCost G A O α hα0 hα1 σ =
      ∑' ans, runDist A O α hα0 hα1 σ ans * G.cost σ ans := by
  rfl

/-- `A` with oracle `O` and infusion parameter `α` is `c`-competitive in game `G` against an
oblivious adversary (Section 2.1, L485–488): there exists a finite additive constant `b ≠ ⊤` such
that `E[ALG(σ)] ≤ c * OPT(σ) + b` for every request sequence `σ`. -/
@[expose]
def IsCompetitive (G : RAGame) (A : PMFRIAAlg G.Req G.Ans)
    (O : PMFOracle G.Req G.Ans) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (c : ℝ≥0∞) : Prop :=
  ∃ b : ℝ≥0∞, b ≠ ⊤ ∧ ∀ σ : List G.Req,
    expectedCost G A O α hα0 hα1 σ ≤ c * G.optCost σ + b

/-- `A` with oracle `O` and infusion parameter `α` is strictly `c`-competitive in game `G`
(zero additive constant `b = 0`): `E[ALG(σ)] ≤ c * OPT(σ)` for every `σ`. -/
@[expose]
def IsStrictlyCompetitive (G : RAGame) (A : PMFRIAAlg G.Req G.Ans)
    (O : PMFOracle G.Req G.Ans) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (c : ℝ≥0∞) : Prop :=
  ∀ σ : List G.Req, expectedCost G A O α hα0 hα1 σ ≤ c * G.optCost σ

/-- Strict `c`-competitiveness implies `c`-competitiveness (with `b = 0`). -/
theorem IsStrictlyCompetitive.isCompetitive {G : RAGame} {A : PMFRIAAlg G.Req G.Ans}
    {O : PMFOracle G.Req G.Ans} {α : ℝ} {hα0 : 0 ≤ α} {hα1 : α ≤ 1} {c : ℝ≥0∞}
    (h : IsStrictlyCompetitive G A O α hα0 hα1 c) :
    IsCompetitive G A O α hα0 hα1 c :=
  ⟨0, ENNReal.zero_ne_top, fun σ => by simpa only [add_zero] using h σ⟩

/-- Expected cost of a literal `BitBufferRIAAlg` with a `BitBufferOracle`. -/
@[expose]
noncomputable def BitBufferRIAAlg.expectedCost (G : RAGame) (A : BitBufferRIAAlg G.Req G.Ans)
    (O : BitBufferOracle G.Req G.Ans A.bufLen) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (σ : List G.Req) : ℝ≥0∞ :=
  Papers.arxiv_2302_05366.expectedCost G A.toPMF (O.toPMF A) α hα0 hα1 σ

/-- Competitiveness of a literal `BitBufferRIAAlg` with a `BitBufferOracle`. -/
@[expose]
def BitBufferRIAAlg.IsCompetitive (G : RAGame) (A : BitBufferRIAAlg G.Req G.Ans)
    (O : BitBufferOracle G.Req G.Ans A.bufLen) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (c : ℝ≥0∞) : Prop :=
  Papers.arxiv_2302_05366.IsCompetitive G A.toPMF (O.toPMF A) α hα0 hα1 c

/-- Strict competitiveness of a literal `BitBufferRIAAlg` with a `BitBufferOracle`. -/
@[expose]
def BitBufferRIAAlg.IsStrictlyCompetitive (G : RAGame) (A : BitBufferRIAAlg G.Req G.Ans)
    (O : BitBufferOracle G.Req G.Ans A.bufLen) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (c : ℝ≥0∞) : Prop :=
  Papers.arxiv_2302_05366.IsStrictlyCompetitive G A.toPMF (O.toPMF A) α hα0 hα1 c

/-! ### Step-additive cost recursion helper -/

/-- Accumulated step-additive cost starting from prefix `(pastReqs, pastAns)` over remaining
requests `remReqs` and answers `remAns`. -/
def additiveCostFrom {Req Ans : Type} (stepCost : List Req → Req → List Ans → Ans → ℝ≥0∞) :
    List Req → List Ans → List Req → List Ans → ℝ≥0∞
  | _, _, [], [] => 0
  | pastReqs, pastAns, r :: rs, a :: as =>
      stepCost pastReqs r pastAns a +
        additiveCostFrom stepCost (pastReqs ++ [r]) (pastAns ++ [a]) rs as
  | _, _, _, _ => ⊤

@[simp]
theorem additiveCostFrom_nil {Req Ans : Type}
    (stepCost : List Req → Req → List Ans → Ans → ℝ≥0∞)
    (pastReqs : List Req) (pastAns : List Ans) :
    additiveCostFrom stepCost pastReqs pastAns [] [] = 0 := by
  rfl

@[simp]
theorem additiveCostFrom_cons {Req Ans : Type}
    (stepCost : List Req → Req → List Ans → Ans → ℝ≥0∞)
    (pastReqs : List Req) (pastAns : List Ans)
    (r : Req) (rs : List Req) (a : Ans) (as : List Ans) :
    additiveCostFrom stepCost pastReqs pastAns (r :: rs) (a :: as) =
      stepCost pastReqs r pastAns a +
        additiveCostFrom stepCost (pastReqs ++ [r]) (pastAns ++ [a]) rs as := by
  rfl

/-- Backward-recursive expected remaining cost for a step-additive game. -/
noncomputable def expectedAdditiveFrom {Req Ans : Type}
    (stepCost : List Req → Req → List Ans → Ans → ℝ≥0∞)
    (A : PMFRIAAlg Req Ans) (O : PMFOracle Req Ans)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    List Req → List Req → List Ans → ℝ≥0∞
  | _, [], _ => 0
  | pastReqs, r :: rs, pastAns =>
      ∑' a, mixPMF α hα0 hα1 (O.oracleStep pastReqs r rs pastAns)
        (A.randStep pastReqs r pastAns) a *
        (stepCost pastReqs r pastAns a +
          expectedAdditiveFrom stepCost A O α hα0 hα1 (pastReqs ++ [r]) rs (pastAns ++ [a]))

@[simp]
theorem expectedAdditiveFrom_nil {Req Ans : Type}
    (stepCost : List Req → Req → List Ans → Ans → ℝ≥0∞)
    (A : PMFRIAAlg Req Ans) (O : PMFOracle Req Ans)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (pastReqs : List Req) (pastAns : List Ans) :
    expectedAdditiveFrom stepCost A O α hα0 hα1 pastReqs [] pastAns = 0 := by
  rfl

@[simp]
theorem expectedAdditiveFrom_cons {Req Ans : Type}
    (stepCost : List Req → Req → List Ans → Ans → ℝ≥0∞)
    (A : PMFRIAAlg Req Ans) (O : PMFOracle Req Ans)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (pastReqs : List Req) (r : Req) (rs : List Req) (pastAns : List Ans) :
    expectedAdditiveFrom stepCost A O α hα0 hα1 pastReqs (r :: rs) pastAns =
      ∑' a, mixPMF α hα0 hα1 (O.oracleStep pastReqs r rs pastAns)
        (A.randStep pastReqs r pastAns) a *
        (stepCost pastReqs r pastAns a +
          expectedAdditiveFrom stepCost A O α hα0 hα1 (pastReqs ++ [r]) rs (pastAns ++ [a])) := by
  rfl

/-- Total additive cost across a prefix-plus-suffix split. -/
theorem additiveCostFrom_append_self {Req Ans : Type}
    (stepCost : List Req → Req → List Ans → Ans → ℝ≥0∞) :
    ∀ (pastReqs remReqs : List Req) (pastAns remAns : List Ans),
      pastAns.length = pastReqs.length →
      remAns.length = remReqs.length →
      additiveCostFrom stepCost [] [] (pastReqs ++ remReqs) (pastAns ++ remAns) =
        additiveCostFrom stepCost [] [] pastReqs pastAns +
          additiveCostFrom stepCost pastReqs pastAns remReqs remAns := by
  suffices h : ∀ (p0 q0 : List Req) (a0 b0 : List Ans) (p1 q1 : List Req) (a1 b1 : List Ans),
      a0.length = p0.length → b0.length = q0.length →
      a1.length = p1.length → b1.length = q1.length →
      additiveCostFrom stepCost p0 a0 (p1 ++ q1) (a1 ++ b1) =
        additiveCostFrom stepCost p0 a0 p1 a1 +
          additiveCostFrom stepCost (p0 ++ p1) (a0 ++ a1) q1 b1 by
    intro pr rr pa ra h1 h2
    simpa using h [] [] [] [] pr rr pa ra rfl rfl h1 h2
  intro p0 q0 a0 b0 p1
  induction p1 generalizing p0 a0 with
  | nil =>
    intro q1 a1 b1 _ _ ha1 _
    cases a1 with
    | nil => simp [additiveCostFrom]
    | cons _ _ => simp at ha1
  | cons r rs ih =>
    intro q1 a1 b1 hp0 hq0 ha1 hb1
    cases a1 with
    | nil => simp at ha1
    | cons a as =>
      simp only [List.cons_append, additiveCostFrom, List.length_cons, Nat.succ.injEq] at ha1 ⊢
      rw [ih (p0 ++ [r]) (a0 ++ [a]) q1 as b1 (by simp [hp0]) hq0 ha1 hb1]
      simp [List.append_assoc, add_assoc]

/-- Evaluating the expectation of an additive cost function over `runFrom` equals the backward
recursion `expectedAdditiveFrom`. -/
theorem tsum_runFrom_additiveCost {Req Ans : Type}
    (stepCost : List Req → Req → List Ans → Ans → ℝ≥0∞)
    (A : PMFRIAAlg Req Ans) (O : PMFOracle Req Ans)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (pastReqs remReqs : List Req) (pastAns : List Ans)
    (hlen : pastAns.length = pastReqs.length) :
    (∑' ans, runFrom A O α hα0 hα1 pastReqs remReqs pastAns ans *
        additiveCostFrom stepCost [] [] (pastReqs ++ remReqs) ans) =
      additiveCostFrom stepCost [] [] pastReqs pastAns +
        expectedAdditiveFrom stepCost A O α hα0 hα1 pastReqs remReqs pastAns := by
  induction remReqs generalizing pastReqs pastAns with
  | nil =>
    simp [runFrom_nil, expectedAdditiveFrom]
  | cons r rs ih =>
    rw [runFrom_cons, tsum_bind_mul]
    simp only [expectedAdditiveFrom]
    have hstep : ∀ a : Ans,
        (∑' ans, runFrom A O α hα0 hα1 (pastReqs ++ [r]) rs (pastAns ++ [a]) ans *
            additiveCostFrom stepCost [] [] (pastReqs ++ r :: rs) ans) =
          additiveCostFrom stepCost [] [] pastReqs pastAns +
            (stepCost pastReqs r pastAns a +
              expectedAdditiveFrom stepCost A O α hα0 hα1
                (pastReqs ++ [r]) rs (pastAns ++ [a])) := by
      intro a
      have heq : pastReqs ++ r :: rs = (pastReqs ++ [r]) ++ rs := by simp
      rw [heq, ih (pastReqs ++ [r]) (pastAns ++ [a]) (by simp [hlen])]
      have h1 := additiveCostFrom_append_self stepCost pastReqs [r] pastAns [a] hlen rfl
      simp only [additiveCostFrom, add_zero] at h1
      rw [h1, add_assoc]
    simp_rw [hstep, mul_add]
    rw [tsum_add, tsum_pmf_mul_const]

/-- For a step-additive game `G` whose cost is `additiveCostFrom stepCost [] []`, `expectedCost`
equals `expectedAdditiveFrom`. -/
theorem expectedCost_eq_expectedAdditiveFrom {G : RAGame}
    (stepCost : List G.Req → G.Req → List G.Ans → G.Ans → ℝ≥0∞)
    (hG : ∀ σ ans, G.cost σ ans = additiveCostFrom stepCost [] [] σ ans)
    (A : PMFRIAAlg G.Req G.Ans) (O : PMFOracle G.Req G.Ans)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (σ : List G.Req) :
    expectedCost G A O α hα0 hα1 σ =
      expectedAdditiveFrom stepCost A O α hα0 hα1 [] σ [] := by
  simp only [expectedCost, runDist, hG]
  have h := tsum_runFrom_additiveCost stepCost A O α hα0 hα1 [] σ [] rfl
  simpa [additiveCostFrom] using h

/-! ### Non-vacuity witness for the RIA request-answer model -/

/-- Non-vacuity witness showing that `RAGame`, `BitBufferRIAAlg`, `BitBufferOracle`, and
`IsStrictlyCompetitive` are jointly inhabited on a nontrivial 2-request, 2-answer game. -/
theorem model_nonvacuous :
    ∃ (G : RAGame) (A : BitBufferRIAAlg G.Req G.Ans) (O : BitBufferOracle G.Req G.Ans A.bufLen),
      A.IsStrictlyCompetitive G O (1 / 2) (by norm_num) (by norm_num) 1 := by
  let G : RAGame :=
    { Req := Bool
      Ans := Bool
      cost := fun σ ans =>
        if ans.length = σ.length then
          ((σ.zip ans).countP fun p => p.1 != p.2 : ℕ)
        else ⊤ }
  let A : BitBufferRIAAlg Bool Bool :=
    { bufLen := 1
      step := fun _ r _ _ => r }
  let O : BitBufferOracle Bool Bool 1 :=
    { advice := fun _ _ _ _ _ => false }
  refine ⟨G, A, O, fun σ => ?_⟩
  have hrun : ∀ pastReqs remReqs pastAns,
      runFrom A.toPMF (O.toPMF A) (1 / 2) (by norm_num) (by norm_num)
        pastReqs remReqs pastAns = PMF.pure (pastAns ++ remReqs) := by
    intro pastReqs remReqs
    induction remReqs generalizing pastReqs with
    | nil =>
      intro pastAns
      simp [runFrom_nil]
    | cons r rs ih =>
      intro pastAns
      rw [runFrom_cons]
      have hrand : A.toPMF.randStep pastReqs r pastAns = PMF.pure r := by
        ext x
        simp only [BitBufferRIAAlg.toPMF, A, PMF.map_apply, PMF.pure_apply]
        by_cases hx : x = r
        · subst hx
          simp only [↓reduceIte, uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, pow_one, Nat.cast_ofNat, tsum_fintype, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
        · simp [hx]
      have horc : (O.toPMF A).oracleStep pastReqs r rs pastAns = PMF.pure r := by
        simp only [BitBufferOracle.toPMF, A]
      rw [hrand, horc, mixPMF_self, PMF.pure_bind, ih (pastReqs ++ [r]) (pastAns ++ [r])]
      simp
  have hcost0 : G.cost σ σ = 0 := by
    have hc : (σ.zip σ).countP (fun p => p.1 != p.2) = 0 := by
      induction σ with
      | nil => rfl
      | cons r rs ih => simp [ih]
    simp [G, hc]
  change expectedCost G A.toPMF (O.toPMF A) (1 / 2) (by norm_num) (by norm_num) σ ≤
    1 * G.optCost σ
  simp only [expectedCost, runDist, hrun, List.nil_append, one_mul]
  rw [tsum_eq_single σ (fun b hb => by simp [PMF.pure_apply, hb])]
  simp [PMF.pure_apply, hcost0]

end Papers.arxiv_2302_05366
