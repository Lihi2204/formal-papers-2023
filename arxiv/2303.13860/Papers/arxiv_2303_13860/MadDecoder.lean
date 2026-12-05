module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madhusudan Kumar Sinha, Arun Pachai Kannu,
   "Generalized Sparse Regression Codes for Short Block Lengths", arXiv:2303.13860 (v1),
   https://arxiv.org/abs/2303.13860v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.MutuallyUnbiasedBases
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2303_13860.Encoding

/-!
# Match and Decode (MAD) Decoder and Noiseless Recovery Guarantees

Formalization of Section IV-A and Section IV-B from Sinha and Kannu,
*Generalized Sparse Regression Codes for Short Block Lengths* (`arXiv:2303.13860v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Correlation `madCorr`, metric `madMetric`, distance identity, residual recursion.
2. Algorithm 1 (`madRun`) in SFE/SSE modes (`DecodeMode`) with support and residual invariants.
3. Theorem 1 (`mad_one_eq_ml`): ML optimality of MAD at `K = 1`.
4. PSK coherence `constelCoherence`, `constelMinDist`, `bpsk`, `qpsk`, phase invariance.
5. Theorem 2 (`mad_recovery*`) and MUB recovery specialization (`mad_recovery_mub`).
-/

public section

namespace Papers.arxiv_2303_13860

open scoped InnerProductSpace ComplexConjugate BigOperators Matrix

/-! ### 1. MAD correlation, metric, distance identity, and residual recursion -/
section MadCorrelation
variable {N L M : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Column correlation `c_i = ⟪a_i, r⟫_𝕜` between residual `r` and column `i`. -/
noncomputable def madCorr (A : Matrix (Fin N) (Fin L) 𝕜) (r : EuclideanSpace 𝕜 (Fin N))
    (i : Fin L) : 𝕜 := ⟪Matrix.frameCol A i, r⟫_𝕜

theorem madCorr_def (A : Matrix (Fin N) (Fin L) 𝕜) (r : EuclideanSpace 𝕜 (Fin N)) (i : Fin L) :
    madCorr A r i = ⟪Matrix.frameCol A i, r⟫_𝕜 := by rfl

/-- MAD symbol-column metric `p_{i,m} = Re(b_m^* c_i) - ‖b_m‖^2 / 2`. -/
noncomputable def madMetric (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜)
    (r : EuclideanSpace 𝕜 (Fin N)) (i : Fin L) (m : Fin M) : ℝ :=
  RCLike.re (star (constel m) * madCorr A r i) - ‖constel m‖ ^ 2 / 2

theorem madMetric_def (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜)
    (r : EuclideanSpace 𝕜 (Fin N)) (i : Fin L) (m : Fin M) : madMetric A constel r i m =
      RCLike.re (star (constel m) * madCorr A r i) - ‖constel m‖ ^ 2 / 2 := by rfl

theorem madMetric_eq_re_inner_sub (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜)
    (r : EuclideanSpace 𝕜 (Fin N)) (i : Fin L) (m : Fin M) : madMetric A constel r i m =
      RCLike.re ⟪constel m • Matrix.frameCol A i, r⟫_𝕜 - ‖constel m‖ ^ 2 / 2 := by
  rw [madMetric_def, madCorr_def, inner_smul_left, RCLike.star_def]

/-- Squared distance identity when `‖a_i‖ = 1`: `‖y - b_m a_i‖^2 = ‖y‖^2 - 2 p_{i,m}`. -/
theorem norm_sub_smul_frameCol_sq {A : Matrix (Fin N) (Fin L) 𝕜} (constel : Fin M → 𝕜)
    (y : EuclideanSpace 𝕜 (Fin N)) {i : Fin L} (hi : ‖Matrix.frameCol A i‖ = 1) (m : Fin M) :
    ‖y - constel m • Matrix.frameCol A i‖ ^ 2 = ‖y‖ ^ 2 - 2 * madMetric A constel y i m := by
  rw [norm_sub_sq (𝕜 := 𝕜), norm_smul, hi, mul_one, ← inner_conj_symm y
    (constel m • Matrix.frameCol A i), RCLike.conj_re, madMetric_eq_re_inner_sub]; ring

/-- Residual correlation recursion `c_i(r - b a_{iHat}) = c_i(r) - b ⟪a_i, a_{iHat}⟫`. -/
theorem madCorr_sub_smul (A : Matrix (Fin N) (Fin L) 𝕜) (r : EuclideanSpace 𝕜 (Fin N)) (b : 𝕜)
    (iHat i : Fin L) : madCorr A (r - b • Matrix.frameCol A iHat) i =
      madCorr A r i - b * ⟪Matrix.frameCol A i, Matrix.frameCol A iHat⟫_𝕜 := by
  simp only [madCorr_def, inner_sub_right, inner_smul_right]

/-- Gram-matrix residual recursion `c_i(r - b a_{iHat}) = c_i(r) - b (Aᴴ * A)_{i, iHat}`. -/
theorem madCorr_sub_smul_gram (A : Matrix (Fin N) (Fin L) 𝕜) (r : EuclideanSpace 𝕜 (Fin N))
    (b : 𝕜) (iHat i : Fin L) : madCorr A (r - b • Matrix.frameCol A iHat) i =
      madCorr A r i - b * (Aᴴ * A) i iHat := by
  rw [madCorr_sub_smul, Matrix.inner_frameCol_eq_conjTranspose_mul]

theorem madCorr_sum_smul {ι : Type*} (A : Matrix (Fin N) (Fin L) 𝕜) (S : Finset ι)
    (α : ι → Fin L) (β : ι → 𝕜) (i : Fin L) :
    madCorr A (∑ k ∈ S, β k • Matrix.frameCol A (α k)) i =
      ∑ k ∈ S, β k * ⟪Matrix.frameCol A i, Matrix.frameCol A (α k)⟫_𝕜 := by
  simp only [madCorr_def, inner_sum, inner_smul_right]

theorem madCorr_mulVec (A : Matrix (Fin N) (Fin L) 𝕜) (x : Fin L → 𝕜) (i : Fin L) :
    madCorr A (WithLp.toLp 2 (A.mulVec x)) i = ∑ j : Fin L, x j * (Aᴴ * A) i j := by
  have hv : WithLp.toLp 2 (A.mulVec x) = ∑ j : Fin L, x j • Matrix.frameCol A j :=
    PiLp.ext fun r ↦ by simp [Matrix.mulVec, dotProduct, Matrix.frameCol_apply, mul_comm]
  rw [hv, madCorr_sum_smul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.inner_frameCol_eq_conjTranspose_mul]

end MadCorrelation

/-! ### 2. Algorithm 1: Explicit MAD decoder -/
section MadAlgorithm

/-- Decoding mode for MAD: sub-block free (`sfe`) or sub-block structured (`sse P`). -/
inductive DecodeMode (K L : ℕ) where | sfe : DecodeMode K L | sse (P : SubblockPartition K L)

/-- State and output of the MAD decoding loop. -/
structure MadOutput (N L M : ℕ) (𝕜 : Type*) where
  /-- Reconstructed `K`-sparse coefficient vector of length `L`. -/
  vec : Fin L → 𝕜
  /-- Reconstructed codeword vector `A *ᵥ vec` in `EuclideanSpace 𝕜 (Fin N)`. -/
  codeword : EuclideanSpace 𝕜 (Fin N)
  /-- Final residual vector `y - codeword`. -/
  residual : EuclideanSpace 𝕜 (Fin N)
  /-- Column indices chosen in order by MAD. -/
  selectedCols : List (Fin L)
  /-- Constellation indices chosen in order by MAD. -/
  selectedSyms : List (Fin M)
  /-- Set of selected column indices. -/
  support : Finset (Fin L)
  /-- Cumulative discarded column indices at termination. -/
  discarded : Finset (Fin L)

/-- Initial discarded column set computed from partial support `S`. -/
def initDiscarded {K L : ℕ} (mode : DecodeMode K L) (S : Finset (Fin L)) : Finset (Fin L) := by
  classical exact match mode with
  | .sfe => S | .sse P => S ∪ Finset.univ.filter fun j ↦
      ∃ i ∈ S, ∃ k : Fin K, i ∈ P.blockCols k ∧ j ∈ P.blockCols k

theorem initDiscarded_def {K L : ℕ} (mode : DecodeMode K L) (S : Finset (Fin L)) :
    initDiscarded mode S = (by classical exact match mode with
      | .sfe => S | .sse P => S ∪ Finset.univ.filter fun j ↦
          ∃ i ∈ S, ∃ k : Fin K, i ∈ P.blockCols k ∧ j ∈ P.blockCols k) := by rfl

@[simp] theorem initDiscarded_empty {K L : ℕ} (mode : DecodeMode K L) :
    initDiscarded mode ∅ = ∅ := by classical cases mode <;> simp [initDiscarded_def]

/-- Updated discarded column set after selecting `iHat`. -/
def updateDiscarded {K L : ℕ} (mode : DecodeMode K L) (D : Finset (Fin L))
    (iHat : Fin L) : Finset (Fin L) := by
  classical exact match mode with
  | .sfe => insert iHat D | .sse P => insert iHat D ∪ Finset.univ.filter fun j ↦
      ∃ k : Fin K, iHat ∈ P.blockCols k ∧ j ∈ P.blockCols k

theorem updateDiscarded_def {K L : ℕ} (mode : DecodeMode K L) (D : Finset (Fin L))
    (iHat : Fin L) : updateDiscarded mode D iHat = (by classical exact match mode with
      | .sfe => insert iHat D | .sse P => insert iHat D ∪ Finset.univ.filter fun j ↦
          ∃ k : Fin K, iHat ∈ P.blockCols k ∧ j ∈ P.blockCols k) := by rfl

theorem mem_updateDiscarded_self {K L : ℕ} (mode : DecodeMode K L) (D : Finset (Fin L))
    (iHat : Fin L) : iHat ∈ updateDiscarded mode D iHat := by
  classical cases mode <;> simp [updateDiscarded_def]

theorem subset_updateDiscarded {K L : ℕ} (mode : DecodeMode K L) (D : Finset (Fin L))
    (iHat : Fin L) : D ⊆ updateDiscarded mode D iHat := by
  classical cases mode <;> intro x hx <;> simp [updateDiscarded_def, hx]

private lemma subset_initDiscarded {K L : ℕ} (mode : DecodeMode K L) (S : Finset (Fin L)) :
    S ⊆ initDiscarded mode S := by
  classical cases mode <;> intro x hx <;> simp [initDiscarded_def, hx]

private lemma updateDiscarded_initDiscarded {K L : ℕ} (mode : DecodeMode K L)
    (S : Finset (Fin L)) (iHat : Fin L) :
    updateDiscarded mode (initDiscarded mode S) iHat = initDiscarded mode (insert iHat S) := by
  classical cases mode with
  | sfe => simp [updateDiscarded_def, initDiscarded_def]
  | sse P =>
    ext j; simp only [updateDiscarded_def, initDiscarded_def, Finset.mem_union, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_univ, true_and]; aesop

/-- Lexicographic rank `i * M + m` on `Fin L × Fin M` favoring smaller `i`, then `m`. -/
def pairRank {L M : ℕ} (p : Fin L × Fin M) : ℕ := p.1.1 * M + p.2.1

theorem pairRank_def {L M : ℕ} (p : Fin L × Fin M) : pairRank p = p.1.1 * M + p.2.1 := by rfl

theorem pairRank_injective {L M : ℕ} : Function.Injective (pairRank (L := L) (M := M)) := by
  intro p q hpq; simp only [pairRank_def] at hpq; have := p.2.2; have := q.2.2
  have h1 : p.1.1 = q.1.1 := by nlinarith
  exact Prod.ext (Fin.ext h1) (Fin.ext (by rw [h1] at hpq; omega))

theorem pairRank_lt_iff {L M : ℕ} (p q : Fin L × Fin M) :
    pairRank p < pairRank q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  simp only [pairRank_def, Fin.lt_def, Fin.ext_iff]; have := p.2.2; have := q.2.2
  constructor <;> intro h
  · rcases lt_trichotomy p.1.1 q.1.1 with hlt | heq | hgt
    exacts [Or.inl hlt, Or.inr ⟨heq, by nlinarith⟩, by have : q.1.1 + 1 ≤ p.1.1 := hgt; nlinarith]
  · rcases h with hlt | ⟨_, _⟩
    exacts [by have : p.1.1 + 1 ≤ q.1.1 := hlt; nlinarith, by nlinarith]

/-- Lexicographically ordered list of all `(i, m) : Fin L × Fin M`. -/
def allPairsLex (L M : ℕ) : List (Fin L × Fin M) :=
  (List.finRange L).flatMap fun i ↦ (List.finRange M).map fun m ↦ (i, m)

private lemma pairwise_allPairsLex (L M : ℕ) :
    (allPairsLex L M).Pairwise fun p q ↦ pairRank p < pairRank q := by
  have hfr (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simpa [Fin.lt_def] using hij
  rw [allPairsLex, List.pairwise_flatMap]
  refine ⟨fun i _ ↦ (List.pairwise_map.mpr ((hfr M).imp fun {a b} hab ↦
    (pairRank_lt_iff (i, a) (i, b)).mpr (Or.inr ⟨rfl, hab⟩))),
    (hfr L).imp fun {_ _} hi _ hp _ hq ↦ ?_⟩
  rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; rcases List.mem_map.mp hq with ⟨_, _, rfl⟩
  exact (pairRank_lt_iff _ _).mpr (Or.inl hi)

section MadLoop
variable {N L M : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Linear scan helper maximizing `madMetric` with strict-`<` updates so earlier `(i, m)` win. -/
noncomputable def pickBestAux (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜)
    (r : EuclideanSpace 𝕜 (Fin N)) : Fin L × Fin M → List (Fin L × Fin M) → Fin L × Fin M
  | best, [] => best
  | best, p :: ps => by
    classical exact if madMetric A constel r best.1 best.2 < madMetric A constel r p.1 p.2 then
      pickBestAux A constel r p ps else pickBestAux A constel r best ps

private lemma pickBestAux_spec (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜)
    (r : EuclideanSpace 𝕜 (Fin N)) : ∀ (ps : List (Fin L × Fin M)) (b : Fin L × Fin M),
      (b :: ps).Pairwise (fun x y ↦ pairRank x < pairRank y) →
      let res := pickBestAux A constel r b ps
      res ∈ b :: ps ∧ ∀ q ∈ b :: ps, madMetric A constel r q.1 q.2 <
        madMetric A constel r res.1 res.2 ∨ (madMetric A constel r res.1 res.2 =
          madMetric A constel r q.1 q.2 ∧ pairRank res ≤ pairRank q) := by
  classical
  let Bet (x y : Fin L × Fin M) : Prop := madMetric A constel r x.1 x.2 < madMetric A constel
    r y.1 y.2 ∨ (madMetric A constel r y.1 y.2 = madMetric A constel r x.1 x.2 ∧
      pairRank y ≤ pairRank x)
  have htr {x y z} (h1 : Bet x y) (h2 : Bet y z) : Bet x z := by
    rcases h1 with a | ⟨a, r1⟩ <;> rcases h2 with c | ⟨c, r2⟩
    exacts [Or.inl (a.trans c), Or.inl (c ▸ a), Or.inl (a ▸ c), Or.inr ⟨c.trans a, r2.trans r1⟩]
  intro ps; induction ps with
  | nil => exact fun b _ ↦ ⟨List.mem_cons_self, fun q hq ↦
      by rw [List.mem_singleton.mp hq]; exact Or.inr ⟨rfl, le_rfl⟩⟩
  | cons p ps ih =>
    intro b hpw; rw [pickBestAux]; have hpwc := List.pairwise_cons.mp hpw
    split_ifs with hlt
    · obtain ⟨hm, hbet⟩ := ih p hpwc.2; refine ⟨List.mem_cons_of_mem _ hm, fun q hq ↦ ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      exacts [htr (Or.inl hlt) (hbet p List.mem_cons_self), hbet q hq']
    · obtain ⟨hm, hbet⟩ := ih b (List.pairwise_cons.mpr ⟨fun y hy ↦
        hpwc.1 y (List.mem_cons_of_mem _ hy), (List.pairwise_cons.mp hpwc.2).2⟩)
      refine ⟨?_, fun q hq ↦ ?_⟩
      · rcases List.mem_cons.mp hm with h1 | h2
        exacts [by rw [h1]; exact List.mem_cons_self,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)]
      · rcases List.mem_cons.mp hq with hqb | hq'
        · rw [hqb]; exact hbet b List.mem_cons_self
        · rcases List.mem_cons.mp hq' with hqp | hqpp
          · have hp_bet : Bet p b := by
              rcases lt_or_eq_of_le (not_lt.mp hlt) with h1 | h2
              · exact Or.inl h1
              · exact Or.inr ⟨h2.symm, (hpwc.1 p List.mem_cons_self).le⟩
            rw [hqp]
            exact htr hp_bet (hbet b List.mem_cons_self)
          · exact hbet q (List.mem_cons_of_mem _ hqpp)

/-- Deterministic argmax selector maximizing `madMetric` over `i ∉ D, m : Fin M`, breaking ties
in favor of smallest `(i, m)`. -/
noncomputable def selectBestPair (hL : 0 < L) (hM : 0 < M) (A : Matrix (Fin N) (Fin L) 𝕜)
    (constel : Fin M → 𝕜) (r : EuclideanSpace 𝕜 (Fin N)) (D : Finset (Fin L)) : Fin L × Fin M :=
  match (allPairsLex L M).filter (fun p ↦ !decide (p.1 ∈ D)) with
  | [] => (⟨0, hL⟩, ⟨0, hM⟩) | p₀ :: ps => pickBestAux A constel r p₀ ps

private lemma selectBestPair_spec (hL : 0 < L) (hM : 0 < M) (A : Matrix (Fin N) (Fin L) 𝕜)
    (constel : Fin M → 𝕜) (r : EuclideanSpace 𝕜 (Fin N)) {D : Finset (Fin L)} {i₀ : Fin L}
    (hi₀ : i₀ ∉ D) : let res := selectBestPair hL hM A constel r D; res.1 ∉ D ∧ ∀ i ∉ D, ∀ m,
      madMetric A constel r i m < madMetric A constel r res.1 res.2 ∨
        (madMetric A constel r res.1 res.2 = madMetric A constel r i m ∧
          pairRank res ≤ pairRank (i, m)) := by
  classical
  have hmem : (i₀, ⟨0, hM⟩) ∈ (allPairsLex L M).filter (fun p ↦ !decide (p.1 ∈ D)) := by
    simp [allPairsLex, hi₀]
  cases hlist : (allPairsLex L M).filter (fun p ↦ !decide (p.1 ∈ D)) with
  | nil => rw [hlist] at hmem; simp at hmem
  | cons p₀ ps =>
    obtain ⟨hm, hb⟩ :=
      pickBestAux_spec A constel r ps p₀ (hlist ▸ (pairwise_allPairsLex L M).filter _)
    have hsel : selectBestPair hL hM A constel r D = pickBestAux A constel r p₀ ps := by
      dsimp [selectBestPair]; rw [hlist]
    rw [hsel]; refine ⟨?_, fun i hi m ↦ hb (i, m) ?_⟩
    · rw [← hlist, List.mem_filter] at hm; simpa using hm.2
    · rw [← hlist, List.mem_filter]; simp [allPairsLex, hi]

theorem selectBestPair_fst_not_mem (hL : 0 < L) (hM : 0 < M) (A : Matrix (Fin N) (Fin L) 𝕜)
    (constel : Fin M → 𝕜) (r : EuclideanSpace 𝕜 (Fin N)) {D : Finset (Fin L)}
    (hD : (Finset.univ.filter fun i : Fin L ↦ i ∉ D).Nonempty) :
    (selectBestPair hL hM A constel r D).1 ∉ D :=
  let ⟨_, hi₀⟩ := hD; (selectBestPair_spec hL hM A constel r (Finset.mem_filter.mp hi₀).2).1

theorem le_madMetric_selectBestPair (hL : 0 < L) (hM : 0 < M) (A : Matrix (Fin N) (Fin L) 𝕜)
    (constel : Fin M → 𝕜) (r : EuclideanSpace 𝕜 (Fin N)) {D : Finset (Fin L)} {i : Fin L}
    (hi : i ∉ D) (m : Fin M) : madMetric A constel r i m ≤
      let p := selectBestPair hL hM A constel r D; madMetric A constel r p.1 p.2 := by
  rcases (selectBestPair_spec hL hM A constel r hi).2 i hi m with h | ⟨h, _⟩
  exacts [h.le, h.symm.le]

theorem pairRank_selectBestPair_le (hL : 0 < L) (hM : 0 < M) (A : Matrix (Fin N) (Fin L) 𝕜)
    (constel : Fin M → 𝕜) (r : EuclideanSpace 𝕜 (Fin N)) {D : Finset (Fin L)} {i : Fin L}
    (hi : i ∉ D) (m : Fin M) (hle : madMetric A constel r (selectBestPair hL hM A constel r D).1
        (selectBestPair hL hM A constel r D).2 ≤ madMetric A constel r i m) :
    pairRank (selectBestPair hL hM A constel r D) ≤ pairRank (i, m) := by
  rcases (selectBestPair_spec hL hM A constel r hi).2 i hi m with h | ⟨_, h⟩
  exacts [by linarith, h]

theorem selectBestPair_eq_of_max_lex (hL : 0 < L) (hM : 0 < M) (A : Matrix (Fin N) (Fin L) 𝕜)
    (constel : Fin M → 𝕜) (r : EuclideanSpace 𝕜 (Fin N)) {D : Finset (Fin L)} {i₀ : Fin L}
    (hi₀ : i₀ ∉ D) (m₀ : Fin M)
    (hmax : ∀ i ∉ D, ∀ m : Fin M, madMetric A constel r i m ≤ madMetric A constel r i₀ m₀)
    (hlex : ∀ i ∉ D, ∀ m : Fin M, madMetric A constel r i m = madMetric A constel r i₀ m₀ →
        pairRank (i₀, m₀) ≤ pairRank (i, m)) :
    selectBestPair hL hM A constel r D = (i₀, m₀) := by
  have hp := selectBestPair_fst_not_mem hL hM A constel r
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  set p := selectBestPair hL hM A constel r D; have hle₂ := hmax p.1 hp p.2
  exact pairRank_injective (le_antisymm (pairRank_selectBestPair_le hL hM A constel r hi₀ m₀ hle₂)
    (hlex p.1 hp p.2 (le_antisymm hle₂ (le_madMetric_selectBestPair hL hM A constel r hi₀ m₀))))

/-- Single Match-Decode-Update step of MAD. -/
noncomputable def madStep {K : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (st : MadOutput N L M 𝕜) :
    MadOutput N L M 𝕜 :=
  let p := selectBestPair hL hM A constel st.residual st.discarded; let bHat := constel p.2
  { vec := fun j ↦ if j = p.1 then st.vec j + bHat else st.vec j
    codeword := st.codeword + bHat • Matrix.frameCol A p.1
    residual := st.residual - bHat • Matrix.frameCol A p.1
    selectedCols := st.selectedCols ++ [p.1], selectedSyms := st.selectedSyms ++ [p.2]
    support := insert p.1 st.support, discarded := updateDiscarded mode st.discarded p.1 }

/-- Definitional unfolding of `madStep`. -/
theorem madStep_def {K : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (st : MadOutput N L M 𝕜) :
    madStep hL hM mode A constel st =
      let p := selectBestPair hL hM A constel st.residual st.discarded
      let bHat := constel p.2
      { vec := fun j ↦ if j = p.1 then st.vec j + bHat else st.vec j
        codeword := st.codeword + bHat • Matrix.frameCol A p.1
        residual := st.residual - bHat • Matrix.frameCol A p.1
        selectedCols := st.selectedCols ++ [p.1], selectedSyms := st.selectedSyms ++ [p.2]
        support := insert p.1 st.support
        discarded := updateDiscarded mode st.discarded p.1 } := by rfl

/-- Recursive MAD loop performing `rem` Match-Decode-Update steps without noise variance. -/
noncomputable def madLoop {K : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) :
    ℕ → MadOutput N L M 𝕜 → MadOutput N L M 𝕜
  | 0, st => st
  | rem + 1, st => madLoop hL hM mode A constel rem (madStep hL hM mode A constel st)

theorem madLoop_zero {K : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (st : MadOutput N L M 𝕜) :
    madLoop hL hM mode A constel 0 st = st := by rfl

theorem madLoop_succ {K : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (rem : ℕ) (st : MadOutput N L M 𝕜) :
    madLoop hL hM mode A constel (rem + 1) st =
      madLoop hL hM mode A constel rem (madStep hL hM mode A constel st) := by rfl

private noncomputable def mkInitSt {K : ℕ} (mode : DecodeMode K L) (A : Matrix (Fin N) (Fin L) 𝕜)
    (y : EuclideanSpace 𝕜 (Fin N)) (xInit : Fin L → 𝕜) (SInit : Finset (Fin L)) :
    MadOutput N L M 𝕜 :=
  { vec := xInit, codeword := WithLp.toLp 2 (A.mulVec xInit)
    residual := y - WithLp.toLp 2 (A.mulVec xInit), selectedCols := [], selectedSyms := []
    support := SInit, discarded := initDiscarded mode SInit }

/-- Full MAD decoder initialized with partial signal `xInit` and support `SInit` (`|SInit| ≤ K`). -/
noncomputable def madRun {K : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (y : EuclideanSpace 𝕜 (Fin N))
    (xInit : Fin L → 𝕜) (SInit : Finset (Fin L)) : MadOutput N L M 𝕜 :=
  madLoop hL hM mode A constel (K - SInit.card)
    { vec := xInit, codeword := WithLp.toLp 2 (A.mulVec xInit)
      residual := y - WithLp.toLp 2 (A.mulVec xInit), selectedCols := [], selectedSyms := []
      support := SInit, discarded := initDiscarded mode SInit }

theorem madRun_def {K : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (y : EuclideanSpace 𝕜 (Fin N))
    (xInit : Fin L → 𝕜) (SInit : Finset (Fin L)) : madRun hL hM mode A constel y xInit SInit =
      madLoop hL hM mode A constel (K - SInit.card)
        { vec := xInit, codeword := WithLp.toLp 2 (A.mulVec xInit)
          residual := y - WithLp.toLp 2 (A.mulVec xInit), selectedCols := [], selectedSyms := []
          support := SInit, discarded := initDiscarded mode SInit } := by rfl

/-- Updating one coordinate of `x` adds `bHat • A.frameCol iHat` to `A *ᵥ x`. -/
theorem mulVec_add_single (A : Matrix (Fin N) (Fin L) 𝕜) (x : Fin L → 𝕜) (iHat : Fin L)
    (bHat : 𝕜) : WithLp.toLp 2 (A.mulVec fun j ↦ if j = iHat then x j + bHat else x j) =
      WithLp.toLp 2 (A.mulVec x) + bHat • Matrix.frameCol A iHat := by
  refine PiLp.ext fun r ↦ ?_
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.frameCol_apply, Matrix.mulVec, dotProduct]
  have hsp : (∑ j : Fin L, A r j * (if j = iHat then x j + bHat else x j)) =
      ∑ j : Fin L, (A r j * x j + if j = iHat then bHat * A r iHat else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by split_ifs with hj <;> [subst hj; skip] <;> ring
  rw [hsp, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

private lemma madLoop_codeword_residual {K : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (y : EuclideanSpace 𝕜 (Fin N)) :
    ∀ rem st, st.codeword = WithLp.toLp 2 (A.mulVec st.vec) → st.residual = y - st.codeword →
      (madLoop hL hM mode A constel rem st).codeword =
          WithLp.toLp 2 (A.mulVec (madLoop hL hM mode A constel rem st).vec) ∧
        (madLoop hL hM mode A constel rem st).residual =
          y - (madLoop hL hM mode A constel rem st).codeword := by
  intro rem; induction rem with
  | zero => exact fun st hcw hres ↦ ⟨hcw, hres⟩
  | succ rem ih =>
    intro st hcw hres; rw [madLoop_succ]
    exact ih _ (by dsimp only [madStep]; rw [hcw, mulVec_add_single])
      (by dsimp only [madStep]; rw [hres]; abel)

/-- `madRun` preserves `codeword = A *ᵥ vec` and `residual = y - A *ᵥ vec`. -/
theorem madRun_residual {K : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (y : EuclideanSpace 𝕜 (Fin N))
    (xInit : Fin L → 𝕜) (SInit : Finset (Fin L)) :
    let out := madRun hL hM mode A constel y xInit SInit
    out.codeword = WithLp.toLp 2 (A.mulVec out.vec) ∧
      out.residual = y - WithLp.toLp 2 (A.mulVec out.vec) :=
  have h := madLoop_codeword_residual hL hM mode A constel y (K - SInit.card)
    (mkInitSt mode A y xInit SInit) rfl rfl
  ⟨h.1, h.2.trans (congrArg (y - ·) h.1)⟩

private lemma madLoop_support_card_le {K : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) :
    ∀ rem st, (∀ j, st.vec j ≠ 0 → j ∈ st.support) →
      (madLoop hL hM mode A constel rem st).support.card ≤ st.support.card + rem ∧
      (∀ j, (madLoop hL hM mode A constel rem st).vec j ≠ 0 →
        j ∈ (madLoop hL hM mode A constel rem st).support) := by
  intro rem; induction rem with
  | zero => exact fun st hsupp ↦ ⟨by simp [madLoop_zero], hsupp⟩
  | succ rem ih =>
    intro st hsupp; rw [madLoop_succ]
    obtain ⟨hc, hs⟩ := ih (madStep hL hM mode A constel st) fun j hj ↦ by
      dsimp only [madStep] at hj ⊢; split_ifs at hj with heq
      exacts [heq ▸ Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (hsupp j hj)]
    exact ⟨hc.trans ((Nat.add_le_add_right (Finset.card_insert_le _ _) _).trans (by omega)), hs⟩

/-- Regardless of coherence, `madRun` yields residual `y - A *ᵥ vec` and support at most `K`. -/
theorem madRun_residual_and_card_le {K : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (y : EuclideanSpace 𝕜 (Fin N))
    (xInit : Fin L → 𝕜) (SInit : Finset (Fin L))
    (hsupp : ∀ j, xInit j ≠ 0 → j ∈ SInit) (hS : SInit.card ≤ K) :
    let o := madRun hL hM mode A constel y xInit SInit
    o.residual = y - WithLp.toLp 2 (A.mulVec o.vec) ∧ (Function.support o.vec).ncard ≤ K := by
  have hcard := madLoop_support_card_le hL hM mode A constel (K - SInit.card)
    (mkInitSt mode A y xInit SInit) hsupp
  have hsub : Function.support (madRun hL hM mode A constel y xInit SInit).vec ⊆
      ((madRun hL hM mode A constel y xInit SInit).support : Set (Fin L)) :=
    fun j hj ↦ hcard.2 j hj
  have hle : (madRun hL hM mode A constel y xInit SInit).support.card ≤ K := by
    have hc1 := hcard.1; dsimp [mkInitSt] at hc1; rw [madRun_def]; exact hc1.trans (by omega)
  exact ⟨(madRun_residual hL hM mode A constel y xInit SInit).2,
    (Set.ncard_le_ncard hsub).trans ((Set.ncard_coe_finset _).trans_le hle)⟩

private lemma madLoop_invariant_of_inv {K : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (Inv : ℕ → MadOutput N L M 𝕜 → Prop)
    (hstep_inv : ∀ rem st, Inv (rem + 1) st →
      (selectBestPair hL hM A constel st.residual st.discarded).1 ∉ st.support ∧
        Inv rem (madStep hL hM mode A constel st)) :
    ∀ rem st, Inv rem st → st.support.card + rem = K → st.selectedCols.Nodup →
      (∀ x ∈ st.selectedCols, x ∈ st.support) → (∀ j, st.vec j ≠ 0 → j ∈ st.support) →
      let out := madLoop hL hM mode A constel rem st
      Inv 0 out ∧ out.support.card = K ∧ out.selectedCols.length = st.selectedCols.length + rem ∧
      out.selectedCols.Nodup ∧ (∀ j, out.vec j ≠ 0 → j ∈ out.support) ∧
      ((∀ j ∈ st.support, st.vec j ≠ 0) → (∀ m, constel m ≠ 0) →
        ∀ j ∈ out.support, out.vec j ≠ 0) := by
  intro rem; induction rem with
  | zero => exact fun st hinv _ hnodup _ hsupp ↦
      ⟨hinv, by rw [madLoop_zero]; omega, rfl, hnodup, hsupp, fun h _ ↦ h⟩
  | succ rem ih =>
    intro st hinv hcard hnodup hsub hsupp; obtain ⟨hp_ns, hinv'⟩ := hstep_inv rem st hinv
    set st' := madStep hL hM mode A constel st
    set p := selectBestPair hL hM A constel st.residual st.discarded
    have hnodup' : st'.selectedCols.Nodup := by
      simp only [st', madStep, List.nodup_append, List.nodup_singleton, List.mem_singleton, ne_eq]
      exact ⟨hnodup, trivial, fun x hx y hy hxy ↦ hp_ns (by rw [← hy, ← hxy]; exact hsub x hx)⟩
    have hsub' : ∀ x ∈ st'.selectedCols, x ∈ st'.support := fun x hx ↦ by
      simp only [st', madStep, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      exacts [Finset.mem_insert_of_mem (hsub x hx), Finset.mem_insert_self _ _]
    have hsupp' : ∀ j, st'.vec j ≠ 0 → j ∈ st'.support := fun j hj ↦ by
      dsimp only [st', madStep] at hj ⊢; split_ifs at hj with hjeq
      exacts [hjeq ▸ Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (hsupp j hj)]
    have hcard' : st'.support.card + rem = K := by
      dsimp only [st', madStep]; rw [Finset.card_insert_of_notMem hp_ns]; omega
    have hres := ih st' hinv' hcard' hnodup' hsub' hsupp'
    rw [madLoop_succ]; refine ⟨hres.1, hres.2.1, ?_, hres.2.2.2.1, hres.2.2.2.2.1, fun hi hne j hj
      ↦ hres.2.2.2.2.2 (fun k hk ↦ ?_) hne j hj⟩
    · rw [hres.2.2.1]; dsimp only [st', madStep]; rw [List.length_append, List.length_singleton]
      ring
    · dsimp only [st', madStep] at hk ⊢; rcases Finset.mem_insert.mp hk with rfl | hk_old
      · have h0 : st.vec p.1 = 0 := by_contra fun hne0 ↦ hp_ns (hsupp p.1 hne0)
        simp [p, h0, hne p.2]
      · split_ifs with heq; exacts [absurd (heq ▸ hk_old) hp_ns, hi k hk_old]

private lemma ncard_support_eq_card_of_iff {K : ℕ} {v : Fin L → 𝕜} {S : Finset (Fin L)}
    (hcard : S.card = K) (hsub : ∀ j, v j ≠ 0 → j ∈ S) (hsup : ∀ j ∈ S, v j ≠ 0) :
    (Function.support v).ncard = K := by
  rw [show Function.support v = (S : Set (Fin L)) by ext j; exact ⟨hsub j, hsup j⟩,
    Set.ncard_coe_finset, hcard]

/-- `madRun` in SFE mode yields support cardinality `K` and `K` nonzero entries. -/
theorem madRun_sfe_card_support {K : ℕ} (hL : 0 < L) (hM : 0 < M) (A : Matrix (Fin N) (Fin L) 𝕜)
    (constel : Fin M → 𝕜) (y : EuclideanSpace 𝕜 (Fin N)) (xInit : Fin L → 𝕜)
    (SInit : Finset (Fin L)) (hS : SInit.card ≤ K) (hKL : K ≤ L)
    (hx_supp : ∀ j, xInit j ≠ 0 → j ∈ SInit) :
    let out := madRun hL hM (DecodeMode.sfe : DecodeMode K L) A constel y xInit SInit
    out.support.card = K ∧ out.selectedCols.length = K - SInit.card ∧
      out.selectedCols.Nodup ∧ (∀ j, out.vec j ≠ 0 → j ∈ out.support) ∧
      ((∀ j ∈ SInit, xInit j ≠ 0) → (∀ m, constel m ≠ 0) →
        (Function.support out.vec).ncard = K) := by
  classical
  let Inv : ℕ → MadOutput N L M 𝕜 → Prop := fun rem st ↦
    st.support.card + rem = K ∧ st.discarded = initDiscarded (.sfe : DecodeMode K L) st.support
  have hstep : ∀ rem st, Inv (rem + 1) st →
      (selectBestPair hL hM A constel st.residual st.discarded).1 ∉ st.support ∧
        Inv rem (madStep hL hM (.sfe : DecodeMode K L) A constel st) := by
    rintro rem st ⟨hcard, hdisc⟩
    have hD : (Finset.univ.filter fun i : Fin L ↦ i ∉ st.discarded).Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
      have hsub : (Finset.univ : Finset (Fin L)) ⊆ st.discarded := fun i _ ↦ by_contra fun hn ↦
        Finset.notMem_empty i (hem ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      have hle := Finset.card_le_card hsub; simp [hdisc, initDiscarded_def] at hle; omega
    have hps : (selectBestPair hL hM A constel st.residual st.discarded).1 ∉ st.support := by
      simpa [hdisc, initDiscarded_def] using
        selectBestPair_fst_not_mem hL hM A constel st.residual hD
    refine ⟨hps, ?_, by simp only [madStep]; rw [hdisc, updateDiscarded_initDiscarded]⟩
    dsimp only [madStep]; rw [Finset.card_insert_of_notMem hps]; omega
  have h := madLoop_invariant_of_inv hL hM (.sfe : DecodeMode K L) A constel Inv hstep
    (K - SInit.card) (mkInitSt (.sfe : DecodeMode K L) A y xInit SInit)
    ⟨by dsimp [mkInitSt]; omega, rfl⟩ (by dsimp [mkInitSt]; omega) List.nodup_nil
    (by simp [mkInitSt]) hx_supp
  exact ⟨h.2.1, by simpa [madRun_def, mkInitSt] using h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    fun hi hne ↦ ncard_support_eq_card_of_iff h.2.1 h.2.2.2.2.1 (h.2.2.2.2.2 hi hne)⟩

/-- `madRun` in SSE mode (for full partition `P`) selects `1` column per sub-block. -/
theorem madRun_sse_card_per_block {K : ℕ} (hL : 0 < L) (hM : 0 < M) {P : SubblockPartition K L}
    (hfull : P.IsFull) (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜)
    (y : EuclideanSpace 𝕜 (Fin N)) (xInit : Fin L → 𝕜) (SInit : Finset (Fin L))
    (hS : SInit.card ≤ K) (hblock : ∀ k : Fin K, (SInit ∩ P.blockCols k).card ≤ 1)
    (hx_supp : ∀ j, xInit j ≠ 0 → j ∈ SInit) :
    let out := madRun hL hM (.sse P) A constel y xInit SInit
    out.support.card = K ∧ (∀ k : Fin K, (out.support ∩ P.blockCols k).card = 1) ∧
      out.selectedCols.length = K - SInit.card ∧ out.selectedCols.Nodup ∧
      (∀ j, out.vec j ≠ 0 → j ∈ out.support) ∧
      ((∀ j ∈ SInit, xInit j ≠ 0) → (∀ m, constel m ≠ 0) →
        (Function.support out.vec).ncard = K) := by
  classical
  let Inv : ℕ → MadOutput N L M 𝕜 → Prop := fun rem st ↦ st.support.card + rem = K ∧
    (∀ k : Fin K, (st.support ∩ P.blockCols k).card ≤ 1) ∧
    st.discarded = initDiscarded (.sse P) st.support
  have hstep : ∀ rem st, Inv (rem + 1) st →
      (selectBestPair hL hM A constel st.residual st.discarded).1 ∉ st.support ∧
        Inv rem (madStep hL hM (.sse P) A constel st) := by
    rintro rem st ⟨hcard, hblk, hdisc⟩
    have hsum_lt : (∑ k : Fin K, (st.support ∩ P.blockCols k).card) < K := by
      rw [← Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_of_subset_left
        Finset.inter_subset_right (Finset.disjoint_of_subset_right Finset.inter_subset_right
          (P.disjoint_blockCols hne))]
      exact (Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦
        Finset.inter_subset_left)).trans_lt (by omega)
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin K, st.support ∩ P.blockCols k₀ = ∅ := by
      by_contra hall; push Not at hall
      have hge : K ≤ ∑ k : Fin K, (st.support ∩ P.blockCols k).card := by
        simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K))) fun k _ ↦
          Nat.succ_le_of_lt (Finset.card_pos.mpr (hall k))
      omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (P.card_blockCols k₀ ▸ P.pos k₀)
    have hi₀_not : i₀ ∉ st.discarded := by
      rw [hdisc, initDiscarded_def, Finset.mem_union, Finset.mem_filter]
      rintro (hi₀S | ⟨_, i, hiS, k, hik, hi₀k⟩)
      · exact Finset.notMem_empty i₀ (hk₀ ▸ Finset.mem_inter.mpr ⟨hi₀S, hi₀⟩)
      · have hk : k = k₀ := by_contra fun hne ↦
          Finset.disjoint_left.mp (P.disjoint_blockCols hne) hi₀k hi₀
        exact Finset.notMem_empty i (hk₀ ▸ Finset.mem_inter.mpr ⟨hiS, hk ▸ hik⟩)
    let p := selectBestPair hL hM A constel st.residual st.discarded
    have hp_not : p.1 ∉ st.discarded := selectBestPair_fst_not_mem hL hM A constel st.residual
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_not⟩⟩
    have hp_ns : p.1 ∉ st.support := fun hm ↦
      hp_not (hdisc ▸ subset_initDiscarded (.sse P) st.support hm)
    refine ⟨hp_ns, ?_, fun k ↦ ?_, ?_⟩
    · dsimp only [madStep]; rw [Finset.card_insert_of_notMem hp_ns]; omega
    · dsimp only [madStep]; refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      rcases Finset.mem_inter.mp ha with ⟨haS, hak⟩; rcases Finset.mem_inter.mp hb with ⟨hbS, hbk⟩
      have hbad (x : Fin L) (hxS : x ∈ st.support) (hxk : x ∈ P.blockCols k)
          (hpk : p.1 ∈ P.blockCols k) : False := hp_not (hdisc ▸ by
        simp only [initDiscarded_def, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]; exact Or.inr ⟨x, hxS, k, hxk, hpk⟩)
      rcases Finset.mem_insert.mp haS with rfl | ha' <;>
        rcases Finset.mem_insert.mp hbS with rfl | hb'
      exacts [rfl, (hbad b hb' hbk hak).elim, (hbad a ha' hak hbk).elim,
        Finset.card_le_one.mp (hblk k) a (Finset.mem_inter.mpr ⟨ha', hak⟩)
          b (Finset.mem_inter.mpr ⟨hb', hbk⟩)]
    · simp only [madStep]; rw [hdisc, updateDiscarded_initDiscarded]
  have h := madLoop_invariant_of_inv hL hM (.sse P) A constel Inv hstep (K - SInit.card)
    (mkInitSt (.sse P) A y xInit SInit) ⟨by dsimp [mkInitSt]; omega, hblock, rfl⟩
    (by dsimp [mkInitSt]; omega) List.nodup_nil (by simp [mkInitSt]) hx_supp
  have hpart : ∀ k : Fin K,
      ((madRun hL hM (.sse P) A constel y xInit SInit).support ∩ P.blockCols k).card = 1 := by
    set outL := madRun hL hM (.sse P) A constel y xInit SInit
    have huniv : Finset.univ.biUnion P.blockCols = (Finset.univ : Finset (Fin L)) := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_biUnion fun _ _ _ _ hne ↦ P.disjoint_blockCols hne]
      rw [SubblockPartition.isFull_def] at hfull
      simp_rw [P.card_blockCols]; exact hfull.trans (Fintype.card_fin L).symm
    have hsum := congrArg Finset.card (show outL.support = Finset.univ.biUnion fun k ↦
        outL.support ∩ P.blockCols k by rw [← Finset.inter_biUnion, huniv, Finset.inter_univ])
    rw [show outL = madLoop hL hM (.sse P) A constel (K - SInit.card)
        (mkInitSt (.sse P) A y xInit SInit) from rfl, Finset.card_biUnion fun _ _ _ _ hne ↦
        Finset.disjoint_of_subset_left Finset.inter_subset_right (Finset.disjoint_of_subset_right
          Finset.inter_subset_right (P.disjoint_blockCols hne)), h.2.1] at hsum
    by_contra hnot; push Not at hnot; obtain ⟨k₀, hk₀⟩ := hnot
    have hlt := Finset.sum_lt_sum (fun k _ ↦ h.1.2.1 k)
      ⟨k₀, Finset.mem_univ _, Nat.lt_of_le_of_ne (h.1.2.1 k₀) hk₀⟩
    simp at hlt; omega
  exact ⟨h.2.1, hpart, by simpa [madRun_def, mkInitSt] using h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    fun hi hne ↦ ncard_support_eq_card_of_iff h.2.1 h.2.2.2.2.1 (h.2.2.2.2.2 hi hne)⟩

end MadLoop
end MadAlgorithm

/-! ### 3. Theorem 1: ML optimality of MAD for `K = 1` -/
section TheoremOneML
variable {N L M : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- For `K = 1` with zero initial partial info and unit-norm columns, MAD is ML optimal. -/
theorem mad_one_eq_ml (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode 1 L)
    {A : Matrix (Fin N) (Fin L) 𝕜} (hA : HasUnitNormCols A)
    (constel : Fin M → 𝕜) (y : EuclideanSpace 𝕜 (Fin N)) :
    let p := selectBestPair hL hM A constel y ∅
    let out := madRun hL hM mode A constel y 0 ∅
    out.selectedCols = [p.1] ∧ out.selectedSyms = [p.2] ∧
      out.codeword = constel p.2 • Matrix.frameCol A p.1 ∧ ∀ i : Fin L, ∀ m : Fin M,
        ‖y - constel p.2 • Matrix.frameCol A p.1‖ ≤ ‖y - constel m • Matrix.frameCol A i‖ := by
  have hrun : madRun hL hM mode A constel y 0 ∅ =
      let p := selectBestPair hL hM A constel y ∅
      { vec := fun j ↦ if j = p.1 then constel p.2 else 0
        codeword := constel p.2 • Matrix.frameCol A p.1
        residual := y - constel p.2 • Matrix.frameCol A p.1, selectedCols := [p.1]
        selectedSyms := [p.2], support := {p.1}, discarded := updateDiscarded mode ∅ p.1 } := by
    simp [madRun_def, madLoop_succ, madLoop_zero, madStep]
  rw [hrun]; refine ⟨rfl, rfl, rfl, fun i m ↦ ?_⟩; set p := selectBestPair hL hM A constel y ∅
  have hsq : ‖y - constel p.2 • Matrix.frameCol A p.1‖ ^ 2 ≤
      ‖y - constel m • Matrix.frameCol A i‖ ^ 2 := by
    rw [hasUnitNormCols_def] at hA
    rw [norm_sub_smul_frameCol_sq constel y (hA p.1) p.2,
      norm_sub_smul_frameCol_sq constel y (hA i) m]
    linarith [le_madMetric_selectBestPair hL hM A constel y (Finset.notMem_empty i) m]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Codeword form of ML optimality at `K = 1`. -/
theorem mad_one_codeword_eq_ml (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode 1 L)
    {A : Matrix (Fin N) (Fin L) 𝕜} (hA : HasUnitNormCols A)
    (constel : Fin M → 𝕜) (y : EuclideanSpace 𝕜 (Fin N)) :
    let out := madRun hL hM mode A constel y 0 ∅
    ∀ i : Fin L, ∀ m : Fin M, ‖y - out.codeword‖ ≤ ‖y - constel m • Matrix.frameCol A i‖ := by
  have h := mad_one_eq_ml hL hM mode hA constel y; dsimp only at h ⊢; rw [h.2.2.1]; exact h.2.2.2

end TheoremOneML

/-! ### 4. PSK constellation coherence and minimum distance -/
section ConstelCoherence

/-- A constellation `constel : Fin M → 𝕜` is PSK if every symbol has unit modulus. -/
def IsPSKConstel {M : ℕ} {𝕜 : Type*} [Norm 𝕜] (constel : Fin M → 𝕜) : Prop :=
  ∀ m : Fin M, ‖constel m‖ = 1

theorem isPSKConstel_def {M : ℕ} {𝕜 : Type*} [Norm 𝕜] (constel : Fin M → 𝕜) :
    IsPSKConstel constel = ∀ m : Fin M, ‖constel m‖ = 1 := by rfl

@[grind =] theorem isPSKConstel_iff {M : ℕ} {𝕜 : Type*} [Norm 𝕜] {constel : Fin M → 𝕜} :
    IsPSKConstel constel ↔ ∀ m : Fin M, ‖constel m‖ = 1 := by rfl

/-- Off-diagonal pairs `(i, m) : Fin M × Fin M` with `i ≠ m`. -/
def offDiagPairs (M : ℕ) : Finset (Fin M × Fin M) :=
  Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 ≠ p.2

theorem offDiagPairs_nonempty {M : ℕ} (hM : 2 ≤ M) : (offDiagPairs M).Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩

variable {M : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Coherence `γ = max_{i ≠ m} Re(b_i^* b_m)` for `2 ≤ M` (defaulting to `-1` when `M ≤ 1`). -/
noncomputable def constelCoherence (constel : Fin M → 𝕜) : ℝ :=
  if h : 2 ≤ M then ((offDiagPairs M).image fun p ↦
    RCLike.re (star (constel p.1) * constel p.2)).max' ((offDiagPairs_nonempty h).image _)
  else -1

theorem constelCoherence_def (constel : Fin M → 𝕜) :
    constelCoherence constel = if h : 2 ≤ M then ((offDiagPairs M).image fun p ↦
      RCLike.re (star (constel p.1) * constel p.2)).max' ((offDiagPairs_nonempty h).image _)
    else -1 := by rfl

/-- Minimum Euclidean distance `min_{i ≠ m} ‖b_i - b_m‖` (`2 ≤ M`). -/
noncomputable def constelMinDist (constel : Fin M → 𝕜) : ℝ :=
  if h : 2 ≤ M then ((offDiagPairs M).image fun p ↦
    ‖constel p.1 - constel p.2‖).min' ((offDiagPairs_nonempty h).image _) else 0

theorem constelMinDist_def (constel : Fin M → 𝕜) :
    constelMinDist constel = if h : 2 ≤ M then ((offDiagPairs M).image fun p ↦
      ‖constel p.1 - constel p.2‖).min' ((offDiagPairs_nonempty h).image _) else 0 := by rfl

theorem le_constelCoherence (constel : Fin M → 𝕜) {i m : Fin M} (him : i ≠ m) :
    RCLike.re (star (constel i) * constel m) ≤ constelCoherence constel := by
  have hM : 2 ≤ M := by have := i.2; have := m.2; by_contra h; exact him (Fin.ext (by omega))
  rw [constelCoherence_def]; split_ifs
  have hmem : (i, m) ∈ offDiagPairs M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, him⟩
  exact Finset.le_max' ((offDiagPairs M).image fun p ↦
    RCLike.re (star (constel p.1) * constel p.2)) _ (Finset.mem_image.mpr ⟨(i, m), hmem, rfl⟩)

/-- Phase invariance: multiplying every symbol by any unit scalar `u` preserves coherence. -/
theorem constelCoherence_phase_invariant (constel : Fin M → 𝕜) {u : 𝕜} (hu : ‖u‖ = 1) :
    constelCoherence (fun m ↦ u * constel m) = constelCoherence constel := by
  have hu_mul : star u * u = (1 : 𝕜) := by rw [RCLike.star_def, RCLike.conj_mul, hu]; simp
  have hpt (a b : Fin M) :
      star (u * constel a) * (u * constel b) = star (constel a) * constel b := by
    rw [star_mul, mul_assoc (star (constel a)), ← mul_assoc (star u) u, hu_mul, one_mul]
  by_cases hM : 2 ≤ M <;> simp only [constelCoherence_def, hM, ↓reduceDIte, hpt]

theorem constelCoherence_le_one {constel : Fin M → 𝕜} (hpsk : IsPSKConstel constel) :
    constelCoherence constel ≤ 1 := by
  rw [constelCoherence_def]; split_ifs
  · refine Finset.max'_le _ _ _ fun x hx ↦ ?_; rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    exact (RCLike.re_le_norm _).trans_eq (by rw [norm_mul, norm_star, hpsk _, hpsk _, mul_one])
  · norm_num

theorem neg_one_le_constelCoherence {constel : Fin M → 𝕜} (hpsk : IsPSKConstel constel) :
    -1 ≤ constelCoherence constel := by
  by_cases hM : 2 ≤ M
  · have hle := le_constelCoherence constel (show (⟨0, by omega⟩ : Fin M) ≠ ⟨1, by omega⟩ by
      simp [Fin.ext_iff])
    have habs : |RCLike.re (star (constel ⟨0, by omega⟩) * constel ⟨1, by omega⟩)| ≤ 1 :=
      (RCLike.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star, hpsk _, hpsk _, mul_one])
    linarith [(abs_le.mp habs).1]
  · rw [constelCoherence_def]; split_ifs; rfl

theorem norm_sub_sq_eq_of_unit {a b : 𝕜} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖a - b‖ ^ 2 = 2 - 2 * RCLike.re (star a * b) := by
  have hnorm (z : 𝕜) : (‖z‖ ^ 2 : ℝ) = RCLike.re (star z * z) := by
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hsymm : RCLike.re (star b * a) = RCLike.re (star a * b) := by
    rw [← RCLike.conj_re (star b * a), ← RCLike.star_def, star_mul, star_star, mul_comm]
  rw [hnorm (a - b), star_sub, sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub,
    ← hnorm a, ← hnorm b, ha, hb, hsymm]; ring

/-- Minimum Euclidean distance formula `d_min = √(2 - 2 γ)` for a PSK constellation (`2 ≤ M`). -/
theorem constelMinDist_eq_sqrt (hM : 2 ≤ M) {constel : Fin M → 𝕜}
    (hpsk : IsPSKConstel constel) :
    constelMinDist constel = Real.sqrt (2 - 2 * constelCoherence constel) := by
  have hmin_eq : constelMinDist constel = ((offDiagPairs M).image fun p ↦
      ‖constel p.1 - constel p.2‖).min' ((offDiagPairs_nonempty hM).image _) := by
    rw [constelMinDist_def]; split_ifs; rfl
  have hγ_eq : constelCoherence constel = ((offDiagPairs M).image fun p ↦
      RCLike.re (star (constel p.1) * constel p.2)).max'
      ((offDiagPairs_nonempty hM).image _) := by rw [constelCoherence_def]; split_ifs; rfl
  have hmem_γ := Finset.max'_mem ((offDiagPairs M).image fun p ↦
    RCLike.re (star (constel p.1) * constel p.2)) ((offDiagPairs_nonempty hM).image _)
  rw [← hγ_eq] at hmem_γ; rcases Finset.mem_image.mp hmem_γ with ⟨p₀, hp₀, hp₀_eq⟩
  refine le_antisymm ?_ ?_
  · rw [hmin_eq]
    have hnorm₀ : ‖constel p₀.1 - constel p₀.2‖ =
        Real.sqrt (2 - 2 * constelCoherence constel) := by
      rw [← hp₀_eq, ← norm_sub_sq_eq_of_unit (hpsk _) (hpsk _), Real.sqrt_sq (norm_nonneg _)]
    exact hnorm₀ ▸ Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p₀, hp₀, rfl⟩)
  · rw [hmin_eq]; refine Finset.le_min' _ _ _ fun x hx ↦ ?_
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    have hle_γ := le_constelCoherence constel (Finset.mem_filter.mp hp).2
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_eq_of_unit (hpsk _) (hpsk _)]
    exact Real.sqrt_le_sqrt (by linarith)

theorem constelCoherence_lt_one_iff_injective {constel : Fin M → 𝕜}
    (hpsk : IsPSKConstel constel) :
    constelCoherence constel < 1 ↔ Function.Injective constel := by
  constructor
  · intro hlt i j hij; by_contra hne
    have h1 := le_constelCoherence constel hne
    have hsq : RCLike.re (star (constel i) * constel j) = 1 := by
      rw [hij, RCLike.star_def, RCLike.conj_mul, hpsk j]; simp
    linarith
  · intro hinj; by_cases hM : 2 ≤ M
    · have hmin_pos : 0 < constelMinDist constel := by
        rw [constelMinDist_def]; split_ifs
        refine (Finset.lt_min'_iff _ _).mpr fun x hx ↦ ?_
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        exact norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne (Finset.mem_filter.mp hp).2))
      rw [constelMinDist_eq_sqrt hM hpsk, Real.sqrt_pos] at hmin_pos; linarith
    · rw [constelCoherence_def]; split_ifs; norm_num

theorem madMetric_of_isPSKConstel {N L : ℕ} (A : Matrix (Fin N) (Fin L) 𝕜) {constel : Fin M → 𝕜}
    (hpsk : IsPSKConstel constel) (r : EuclideanSpace 𝕜 (Fin N)) (i : Fin L) (m : Fin M) :
    madMetric A constel r i m = RCLike.re ⟪constel m • Matrix.frameCol A i, r⟫_𝕜 - 1 / 2 := by
  rw [madMetric_eq_re_inner_sub, hpsk m, one_pow]

/-- Standard BPSK constellation `{+1, -1}`. -/
def bpsk (𝕜 : Type*) [Ring 𝕜] : Fin 2 → 𝕜 := ![1, -1]

theorem bpsk_def (𝕜 : Type*) [Ring 𝕜] : bpsk 𝕜 = ![1, -1] := by rfl

theorem isPSKConstel_bpsk : IsPSKConstel (bpsk 𝕜) := fun m ↦ by fin_cases m <;> simp [bpsk]

theorem constelCoherence_bpsk : constelCoherence (bpsk 𝕜) = -1 := by
  rw [constelCoherence_def]; split_ifs
  · refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_) (Finset.le_max' _ _
      (Finset.mem_image.mpr ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩,
        by simp [bpsk]⟩))
    rcases Finset.mem_image.mp hx with ⟨⟨a, b⟩, hp, rfl⟩
    have hne : a ≠ b := (Finset.mem_filter.mp hp).2
    fin_cases a <;> fin_cases b <;> simp_all [bpsk]
  · omega

/-- Standard QPSK constellation `{+1, -1, +i, -i}`. -/
def qpsk : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

theorem qpsk_def : qpsk = ![1, -1, Complex.I, -Complex.I] := by rfl

theorem isPSKConstel_qpsk : IsPSKConstel qpsk := fun m ↦ by fin_cases m <;> simp [qpsk]

theorem constelCoherence_qpsk : constelCoherence qpsk = 0 := by
  rw [constelCoherence_def]; split_ifs
  · refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_) (Finset.le_max' _ _
      (Finset.mem_image.mpr ⟨(0, 2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩,
        by simp [qpsk]⟩))
    rcases Finset.mem_image.mp hx with ⟨⟨a, b⟩, hp, rfl⟩
    have hne : a ≠ b := (Finset.mem_filter.mp hp).2
    fin_cases a <;> fin_cases b <;> simp_all [qpsk]
  · omega

end ConstelCoherence

/-! ### 5. Theorem 2: Noiseless recovery of MAD and MUB specialization -/
section TheoremTwoRecovery

/-- Support-selection validity: injective `α` for SFE and `P.IsValidSelection α` for SSE. -/
def ModeValidSelection {K L : ℕ} (mode : DecodeMode K L) (α : Fin K → Fin L) : Prop :=
  match mode with | .sfe => Function.Injective α | .sse P => P.IsValidSelection α

theorem modeValidSelection_def {K L : ℕ} (mode : DecodeMode K L) (α : Fin K → Fin L) :
    ModeValidSelection mode α =
      (match mode with | .sfe => Function.Injective α | .sse P => P.IsValidSelection α) := by
  rfl

theorem ModeValidSelection.injective {K L : ℕ} {mode : DecodeMode K L} {α : Fin K → Fin L}
    (h : ModeValidSelection mode α) : Function.Injective α := by
  cases mode with | sfe => exact h | sse P => exact SubblockPartition.IsValidSelection.injective h

private def ModeCompatible {K L : ℕ} (mode : DecodeMode K L) (S : Finset (Fin L)) : Prop :=
  match mode with | .sfe => True | .sse P => ∀ k : Fin K, (S ∩ P.blockCols k).card ≤ 1

private lemma modeCompatible_image_of_valid {K L : ℕ} {mode : DecodeMode K L}
    {α : Fin K → Fin L} (hα : ModeValidSelection mode α) :
    ModeCompatible mode (Finset.univ.image α) := by
  classical cases mode with
  | sfe => trivial
  | sse P =>
    rw [modeValidSelection_def] at hα; dsimp only at hα
    rw [SubblockPartition.isValidSelection_def] at hα
    intro k; refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    rcases Finset.mem_inter.mp ha with ⟨haS, hak⟩; rcases Finset.mem_inter.mp hb with ⟨hbS, hbk⟩
    rcases Finset.mem_image.mp haS with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hbS with ⟨k₂, _, rfl⟩
    have hk₁ : k₁ = k := by_contra fun h ↦
      Finset.disjoint_left.mp (P.disjoint_blockCols h) (hα k₁) hak
    have hk₂ : k₂ = k := by_contra fun h ↦
      Finset.disjoint_left.mp (P.disjoint_blockCols h) (hα k₂) hbk
    rw [hk₁, hk₂]

private lemma toLp_mulVec_ite {N L : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (A : Matrix (Fin N) (Fin L) 𝕜) (S : Finset (Fin L)) (f : Fin L → 𝕜) :
    WithLp.toLp 2 (A.mulVec fun j ↦ if j ∈ S then f j else 0) =
      ∑ j ∈ S, f j • Matrix.frameCol A j := by
  refine PiLp.ext fun r ↦ ?_
  simp only [Matrix.mulVec, dotProduct, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.frameCol_apply]
  have hrew : (∑ j : Fin L, A r j * if j ∈ S then f j else 0) =
      ∑ j : Fin L, if j ∈ S then f j * A r j else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hrew, Finset.sum_ite_mem, Finset.univ_inter]

section RecoveryBody
variable {N L M : ℕ} {𝕜 : Type*} [RCLike 𝕜]

private lemma re_inner_sum_sub_le (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜)
    (hA : HasUnitNormCols A) (hpsk : IsPSKConstel constel)
    (S : Finset (Fin L)) (mTrue : Fin L → Fin M) {i : Fin L} (hi : i ∉ S) (m : Fin M) :
    |RCLike.re ⟪constel m • Matrix.frameCol A i,
        ∑ j ∈ S, constel (mTrue j) • Matrix.frameCol A j⟫_𝕜| ≤
      (S.card : ℝ) * A.colMutualCoherence := by
  rw [hasUnitNormCols_def] at hA
  have hsum : ⟪constel m • Matrix.frameCol A i,
      ∑ j ∈ S, constel (mTrue j) • Matrix.frameCol A j⟫_𝕜 = ∑ j ∈ S,
        star (constel m) * constel (mTrue j) * ⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜 := by
    rw [inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_smul_left, inner_smul_right, RCLike.star_def]; ring
  calc |RCLike.re ⟪constel m • Matrix.frameCol A i,
        ∑ j ∈ S, constel (mTrue j) • Matrix.frameCol A j⟫_𝕜|
      ≤ ‖∑ j ∈ S, star (constel m) * constel (mTrue j) *
          ⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ := hsum ▸ RCLike.abs_re_le_norm _
    _ ≤ ∑ j ∈ S, ‖star (constel m) * constel (mTrue j) *
          ⟪Matrix.frameCol A i, Matrix.frameCol A j⟫_𝕜‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ S, A.colMutualCoherence := Finset.sum_le_sum fun j hj ↦ by
          rw [norm_mul, norm_mul, norm_star, hpsk m, hpsk (mTrue j), one_mul, one_mul]
          have hc := Matrix.norm_inner_frameCol_le_colMutualCoherence A
            (show i ≠ j by rintro rfl; exact hi hj)
          rwa [hA i, hA j, mul_one, mul_one] at hc
    _ = (S.card : ℝ) * A.colMutualCoherence := by simp

/-- Correct-column, correct-symbol metric lower bound `1 / 2 - (|S| - 1) μ ≤ p_{i₀, mTrue i₀}`. -/
theorem mad_cmet_bound (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜)
    (hA : HasUnitNormCols A) (hpsk : IsPSKConstel constel)
    (S : Finset (Fin L)) (mTrue : Fin L → Fin M) {i₀ : Fin L} (hi₀ : i₀ ∈ S) :
    let r := ∑ j ∈ S, constel (mTrue j) • Matrix.frameCol A j
    1 / 2 - ((S.card : ℝ) - 1) * A.colMutualCoherence ≤ madMetric A constel r i₀ (mTrue i₀) := by
  classical intro r
  have hsplit := (Finset.add_sum_erase S (fun j ↦ constel (mTrue j) • Matrix.frameCol A j) hi₀).symm
  have hself : RCLike.re ⟪constel (mTrue i₀) • Matrix.frameCol A i₀,
      constel (mTrue i₀) • Matrix.frameCol A i₀⟫_𝕜 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, norm_smul, hpsk _,
      (hasUnitNormCols_def A).mp hA _, mul_one, one_pow, RCLike.ofReal_one, RCLike.one_re]
  have hinter := (abs_le.mp (re_inner_sum_sub_le A constel hA hpsk (S.erase i₀) mTrue
    (Finset.notMem_erase i₀ S) (mTrue i₀))).1
  rw [Finset.card_erase_of_mem hi₀, Nat.cast_sub (Finset.one_le_card.mpr ⟨i₀, hi₀⟩),
    Nat.cast_one] at hinter
  dsimp only [r]; rw [madMetric_of_isPSKConstel A hpsk, hsplit, inner_add_right, map_add, hself]
  linarith

/-- Correct-column, wrong-symbol metric upper bound `p_{i₀, m} ≤ γ + (|S| - 1) μ - 1 / 2`. -/
theorem mad_wmet1_bound (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜)
    (hA : HasUnitNormCols A) (hpsk : IsPSKConstel constel) (S : Finset (Fin L))
    (mTrue : Fin L → Fin M) {i₀ : Fin L} (hi₀ : i₀ ∈ S) {m : Fin M} (hm : m ≠ mTrue i₀) :
    let r := ∑ j ∈ S, constel (mTrue j) • Matrix.frameCol A j
    madMetric A constel r i₀ m ≤
      constelCoherence constel + ((S.card : ℝ) - 1) * A.colMutualCoherence - 1 / 2 := by
  classical intro r
  have hsplit := (Finset.add_sum_erase S (fun j ↦ constel (mTrue j) • Matrix.frameCol A j) hi₀).symm
  have hdiag : RCLike.re ⟪constel m • Matrix.frameCol A i₀,
      constel (mTrue i₀) • Matrix.frameCol A i₀⟫_𝕜 ≤ constelCoherence constel := by
    rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      (hasUnitNormCols_def A).mp hA i₀, one_pow, RCLike.ofReal_one, mul_one, ← RCLike.star_def]
    exact le_constelCoherence constel hm
  have hinter := (abs_le.mp (re_inner_sum_sub_le A constel hA hpsk (S.erase i₀) mTrue
    (Finset.notMem_erase i₀ S) m)).2
  rw [Finset.card_erase_of_mem hi₀, Nat.cast_sub (Finset.one_le_card.mpr ⟨i₀, hi₀⟩),
    Nat.cast_one] at hinter
  dsimp only [r]
  rw [madMetric_of_isPSKConstel A hpsk, hsplit, inner_add_right, map_add]; linarith

/-- Wrong-column metric upper bound `p_{i, m} ≤ |S| μ - 1 / 2` for `i ∉ S`. -/
theorem mad_wmet2_bound (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜)
    (hA : HasUnitNormCols A) (hpsk : IsPSKConstel constel)
    (S : Finset (Fin L)) (mTrue : Fin L → Fin M) {i : Fin L} (hi : i ∉ S) (m : Fin M) :
    let r := ∑ j ∈ S, constel (mTrue j) • Matrix.frameCol A j
    madMetric A constel r i m ≤ (S.card : ℝ) * A.colMutualCoherence - 1 / 2 := by
  intro r; have hinter := (abs_le.mp (re_inner_sum_sub_le A constel hA hpsk S mTrue hi m)).2
  rw [madMetric_of_isPSKConstel A hpsk]; linarith

private lemma madLoop_recovery_of_mul_lt {K R : ℕ} (hL : 0 < L) (hM : 0 < M)
    (mode : DecodeMode K L) (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜)
    (hA : HasUnitNormCols A) (hpsk : IsPSKConstel constel) (S_true : Finset (Fin L))
    (mTrue : Fin L → Fin M) (hS_true : S_true.card = K) (hcompat : ModeCompatible mode S_true)
    (hcond : 2 * (R : ℝ) * A.colMutualCoherence <
      min (1 + A.colMutualCoherence) (1 + 2 * A.colMutualCoherence - constelCoherence constel)) :
    ∀ rem st, rem ≤ R → st.support ⊆ S_true → st.support.card + rem = K →
      st.vec = (fun j ↦ if j ∈ st.support then constel (mTrue j) else 0) →
      st.codeword = WithLp.toLp 2 (A.mulVec st.vec) →
      st.residual = (∑ j ∈ S_true, constel (mTrue j) • Matrix.frameCol A j) - st.codeword →
      st.support ⊆ st.discarded → st.discarded ∩ S_true ⊆ st.support →
      let out := madLoop hL hM mode A constel rem st
      out.support = S_true ∧ out.vec = (fun j ↦ if j ∈ S_true then constel (mTrue j) else 0) ∧
        out.codeword = (∑ j ∈ S_true, constel (mTrue j) • Matrix.frameCol A j) ∧
        out.residual = 0 := by
  classical intro rem; induction rem with
  | zero =>
    intro st _ hsub hcard hvec hcw hres _ _
    have hsup : st.support = S_true := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hvec' : st.vec = fun j ↦ if j ∈ S_true then constel (mTrue j) else 0 := hsup ▸ hvec
    have hcw' : st.codeword = ∑ j ∈ S_true, constel (mTrue j) • Matrix.frameCol A j := by
      rw [hcw, hvec']; exact toLp_mulVec_ite A S_true (fun j ↦ constel (mTrue j))
    rw [madLoop_zero]; exact ⟨hsup, hvec', hcw', by rw [hres, hcw', sub_self]⟩
  | succ rem ih =>
    intro st hrem hsub hcard hvec hcw hres hsupp_disc hdisc_inter
    let T : Finset (Fin L) := S_true \ st.support
    have hdisj : Disjoint st.support T := disjoint_sdiff_self_right
    have hunion : st.support ∪ T = S_true := Finset.union_sdiff_of_subset hsub
    have hTcard : T.card = rem + 1 := by
      have hc := Finset.card_union_of_disjoint hdisj; rw [hunion, hS_true] at hc; omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    have hi₀_ndisc : i₀ ∉ st.discarded := fun hm ↦ (Finset.mem_sdiff.mp hi₀).2
      (hdisc_inter (Finset.mem_inter.mpr ⟨hm, (Finset.mem_sdiff.mp hi₀).1⟩))
    have hres_eq : st.residual = ∑ j ∈ T, constel (mTrue j) • Matrix.frameCol A j := by
      have hcw_sum : st.codeword = ∑ j ∈ st.support, constel (mTrue j) • Matrix.frameCol A j := by
        rw [hcw, hvec]; exact toLp_mulVec_ite A st.support (fun j ↦ constel (mTrue j))
      rw [hres, hcw_sum, ← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    set p := selectBestPair hL hM A constel st.residual st.discarded
    have hp_ndisc := selectBestPair_fst_not_mem hL hM A constel st.residual
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_ndisc⟩⟩
    have hp_nsupp : p.1 ∉ st.support := fun hm ↦ hp_ndisc (hsupp_disc hm)
    have hle_best := le_madMetric_selectBestPair hL hM A constel st.residual hi₀_ndisc (mTrue i₀)
    have hcmet := mad_cmet_bound A constel hA hpsk T mTrue hi₀
    rw [← hres_eq, hTcard, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hcmet
    have hμ := Matrix.colMutualCoherence_nonneg A
    have hrem_le : (rem : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast hrem
    have hcond1 := lt_of_lt_of_le hcond (min_le_left _ _)
    have hcond2 := lt_of_lt_of_le hcond (min_le_right _ _)
    have hpT : p.1 ∈ T := by
      by_contra hp_nT; have hw2 := mad_wmet2_bound A constel hA hpsk T mTrue hp_nT p.2
      rw [← hres_eq, hTcard, Nat.cast_add, Nat.cast_one] at hw2
      have := mul_le_mul_of_nonneg_right (by linarith : (2 * (rem : ℝ) + 1) ≤ 2 * (R : ℝ) - 1) hμ
      linarith
    have hpm : p.2 = mTrue p.1 := by
      by_contra hne; have hw1 := mad_wmet1_bound A constel hA hpsk T mTrue hpT hne
      rw [← hres_eq, hTcard, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hw1
      have := mul_le_mul_of_nonneg_right (by linarith : 2 * (rem : ℝ) ≤ 2 * (R : ℝ) - 2) hμ
      linarith
    have hp_true : p.1 ∈ S_true := (Finset.mem_sdiff.mp hpT).1
    let st' := madStep hL hM mode A constel st
    have hvec' : st'.vec = fun j ↦ if j ∈ st'.support then constel (mTrue j) else 0 := by
      funext j; dsimp only [st', madStep]
      change (if j = p.1 then st.vec j + constel p.2 else st.vec j) =
        if j ∈ insert p.1 st.support then constel (mTrue j) else 0
      by_cases hj : j = p.1 <;> simp [hj, hvec, hp_nsupp, hpm]
    have hdisc_inter' : st'.discarded ∩ S_true ⊆ st'.support := by
      intro j hj; obtain ⟨hjD, hjS⟩ := Finset.mem_inter.mp hj
      cases mode with
      | sfe =>
        dsimp only [st', madStep, updateDiscarded_def] at hjD ⊢
        rcases Finset.mem_insert.mp hjD with rfl | hjD'
        exacts [Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (hdisc_inter (Finset.mem_inter.mpr ⟨hjD', hjS⟩))]
      | sse P =>
        dsimp only [st', madStep, updateDiscarded_def] at hjD ⊢
        rcases Finset.mem_union.mp hjD with hjD1 | hjblk
        · rcases Finset.mem_insert.mp hjD1 with rfl | hjD'
          exacts [Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem (hdisc_inter (Finset.mem_inter.mpr ⟨hjD', hjS⟩))]
        · rcases (Finset.mem_filter.mp hjblk).2 with ⟨k, hpk, hjk⟩
          exact (Finset.card_le_one.mp (hcompat k) j (Finset.mem_inter.mpr ⟨hjS, hjk⟩) p.1
            (Finset.mem_inter.mpr ⟨hp_true, hpk⟩)) ▸ Finset.mem_insert_self _ _
    rw [madLoop_succ]; refine ih st' (by omega) (Finset.insert_subset_iff.mpr ⟨hp_true, hsub⟩)
      ?_ hvec' ?_ ?_ ?_ hdisc_inter'
    · dsimp only [st', madStep]; rw [Finset.card_insert_of_notMem hp_nsupp]; omega
    · dsimp only [st', madStep]; rw [hcw, mulVec_add_single]
    · dsimp only [st', madStep]; rw [hres]; abel
    · exact Finset.insert_subset_iff.mpr ⟨mem_updateDiscarded_self mode st.discarded p.1,
        hsupp_disc.trans (subset_updateDiscarded mode st.discarded p.1)⟩

private noncomputable def pickSym {K : ℕ} (hM : 0 < M) (α : Fin K → Fin L)
    (mTrue : Fin K → Fin M) (j : Fin L) : Fin M :=
  by classical exact if h : ∃ k, α k = j then mTrue h.choose else ⟨0, hM⟩

private lemma pickSym_apply {K : ℕ} (hM : 0 < M) {α : Fin K → Fin L} (hα : Function.Injective α)
    (mTrue : Fin K → Fin M) (k : Fin K) : pickSym hM α mTrue (α k) = mTrue k := by
  classical have h : ∃ k', α k' = α k := ⟨k, rfl⟩
  simp only [pickSym, h, ↓reduceDIte]; exact congrArg mTrue (hα h.choose_spec)

private lemma sparseVec_eq_ite_image {K : ℕ} (hM : 0 < M) {α : Fin K → Fin L}
    (hα : Function.Injective α) (constel : Fin M → 𝕜) (mTrue : Fin K → Fin M) :
    sparseVec α (constel ∘ mTrue) =
      fun j ↦ if j ∈ Finset.univ.image α then constel (pickSym hM α mTrue j) else 0 := by
  funext j; by_cases hj : j ∈ Finset.univ.image α
  · rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, sparseVec_apply_of_injective hα,
      Function.comp_apply, pickSym_apply hM hα]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, sparseVec_eq_zero_of_not_mem_range]
    rintro ⟨k, rfl⟩; exact hj (Finset.mem_image_of_mem _ (Finset.mem_univ k))

/-- Partial-initialization noiseless recovery for MAD under
`2 * R * μ < min (1 + μ) (1 + 2 * μ - γ)` where `K - SInit.card ≤ R`. -/
theorem madRun_recovery_of_mul_lt {K R : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (hA : HasUnitNormCols A)
    (hpsk : IsPSKConstel constel) {α : Fin K → Fin L} (hα : ModeValidSelection mode α)
    (mTrue : Fin K → Fin M) (xInit : Fin L → 𝕜) (SInit : Finset (Fin L))
    (hS_sub : SInit ⊆ Finset.univ.image α) (hx_zero : ∀ j ∉ SInit, xInit j = 0)
    (hx_match : ∀ k, α k ∈ SInit → xInit (α k) = constel (mTrue k)) (hR : K - SInit.card ≤ R)
    (hcond : 2 * (R : ℝ) * A.colMutualCoherence <
      min (1 + A.colMutualCoherence) (1 + 2 * A.colMutualCoherence - constelCoherence constel)) :
    let xTrue := sparseVec α (constel ∘ mTrue); let y := sseCodeword A α (constel ∘ mTrue)
    let out := madRun hL hM mode A constel y xInit SInit
    out.vec = xTrue ∧ out.codeword = y ∧ out.residual = 0 ∧
      out.support = Finset.univ.image α := by
  classical
  let S_true : Finset (Fin L) := Finset.univ.image α; let mExt := pickSym hM α mTrue
  have hS_card : S_true.card = K := by
    rw [Finset.card_image_of_injective _ hα.injective, Finset.card_fin]
  have hxTrue := sparseVec_eq_ite_image hM hα.injective constel mTrue
  have hxInit_eq : xInit = fun j ↦ if j ∈ SInit then constel (mExt j) else 0 := by
    funext j; by_cases hj : j ∈ SInit
    · rcases Finset.mem_image.mp (hS_sub hj) with ⟨k, _, rfl⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, hx_match k hj]
      dsimp only [mExt]; rw [pickSym_apply hM hα.injective]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, hx_zero j hj]
  have hy_sum : sseCodeword A α (constel ∘ mTrue) =
      ∑ j ∈ S_true, constel (mExt j) • Matrix.frameCol A j := by
    rw [sseCodeword_eq_mulVec, hxTrue]; exact toLp_mulVec_ite A S_true (fun j ↦ constel (mExt j))
  have hcompat := modeCompatible_image_of_valid hα
  let st₀ : MadOutput N L M 𝕜 := mkInitSt mode A (sseCodeword A α (constel ∘ mTrue)) xInit SInit
  have hS_le : SInit.card ≤ K := (Finset.card_le_card hS_sub).trans_eq hS_card
  have hdisc_inter : st₀.discarded ∩ S_true ⊆ st₀.support := by
    intro j hj; obtain ⟨hjD, hjS⟩ := Finset.mem_inter.mp hj
    cases mode with
    | sfe => simpa [st₀, mkInitSt, initDiscarded_def] using hjD
    | sse P =>
      dsimp only [st₀, mkInitSt, initDiscarded_def] at hjD ⊢
      rcases Finset.mem_union.mp hjD with hjS₀ | hjblk
      · exact hjS₀
      · rcases (Finset.mem_filter.mp hjblk).2 with ⟨i, hi, k, hik, hjk⟩
        exact (Finset.card_le_one.mp (hcompat k) j (Finset.mem_inter.mpr ⟨hjS, hjk⟩) i
          (Finset.mem_inter.mpr ⟨hS_sub hi, hik⟩)) ▸ hi
  have hloop := madLoop_recovery_of_mul_lt hL hM mode A constel hA hpsk S_true mExt hS_card
    hcompat hcond (K - SInit.card) st₀ hR hS_sub (by dsimp [st₀, mkInitSt]; omega) hxInit_eq rfl
    (by dsimp only [st₀, mkInitSt]; rw [hy_sum]) (subset_initDiscarded mode SInit) hdisc_inter
  exact ⟨hloop.2.1.trans hxTrue.symm, hloop.2.2.1.trans hy_sum.symm, hloop.2.2.2, hloop.1⟩

/-- Unified noiseless recovery of MAD under `2 * K * μ < min (1 + μ) (1 + 2 * μ - γ)`. -/
theorem mad_recovery_of_mul_lt {K : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (hA : HasUnitNormCols A)
    (hpsk : IsPSKConstel constel) {α : Fin K → Fin L} (hα : ModeValidSelection mode α)
    (mTrue : Fin K → Fin M) (hcond : 2 * (K : ℝ) * A.colMutualCoherence <
      min (1 + A.colMutualCoherence) (1 + 2 * A.colMutualCoherence - constelCoherence constel)) :
    let xTrue := sparseVec α (constel ∘ mTrue); let y := sseCodeword A α (constel ∘ mTrue)
    let out := madRun hL hM mode A constel y 0 ∅
    out.vec = xTrue ∧ out.codeword = y ∧ out.residual = 0 ∧
      out.support = Finset.univ.image α :=
  madRun_recovery_of_mul_lt hL hM mode A constel hA hpsk hα mTrue 0 ∅
    (Finset.empty_subset _) (fun _ _ ↦ rfl) (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    (by simp) hcond

/-- Noiseless recovery of MAD when `0 < μ` and
`K < min ((1 + μ) / (2 * μ)) ((1 + 2 * μ - γ) / (2 * μ))` in both SFE and SSE modes. -/
theorem mad_recovery {K : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (hA : HasUnitNormCols A)
    (hpsk : IsPSKConstel constel) {α : Fin K → Fin L} (hα : ModeValidSelection mode α)
    (mTrue : Fin K → Fin M) (hμ : 0 < A.colMutualCoherence)
    (hcond : (K : ℝ) < min ((1 + A.colMutualCoherence) / (2 * A.colMutualCoherence))
      ((1 + 2 * A.colMutualCoherence - constelCoherence constel) / (2 * A.colMutualCoherence))) :
    let xTrue := sparseVec α (constel ∘ mTrue); let y := sseCodeword A α (constel ∘ mTrue)
    let out := madRun hL hM mode A constel y 0 ∅
    out.vec = xTrue ∧ out.codeword = y ∧ out.residual = 0 ∧
      out.support = Finset.univ.image α := by
  have h2μ : 0 < 2 * A.colMutualCoherence := by linarith
  have h1 := (lt_div_iff₀ h2μ).mp (lt_of_lt_of_le hcond (min_le_left _ _))
  have h2 := (lt_div_iff₀ h2μ).mp (lt_of_lt_of_le hcond (min_le_right _ _))
  exact mad_recovery_of_mul_lt hL hM mode A constel hA hpsk hα mTrue
    (lt_min (by linarith) (by linarith))

/-- Noiseless recovery of MAD for orthogonal dictionaries (`μ = 0`) and injective PSK. -/
theorem mad_recovery_of_coherence_zero {K : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (hA : HasUnitNormCols A)
    (hpsk : IsPSKConstel constel) (hinj : Function.Injective constel) {α : Fin K → Fin L}
    (hα : ModeValidSelection mode α) (mTrue : Fin K → Fin M) (hμ0 : A.colMutualCoherence = 0) :
    let xTrue := sparseVec α (constel ∘ mTrue); let y := sseCodeword A α (constel ∘ mTrue)
    let out := madRun hL hM mode A constel y 0 ∅
    out.vec = xTrue ∧ out.codeword = y ∧ out.residual = 0 ∧
      out.support = Finset.univ.image α := by
  have hγ := (constelCoherence_lt_one_iff_injective hpsk).mpr hinj
  exact mad_recovery_of_mul_lt hL hM mode A constel hA hpsk hα mTrue
    (by rw [hμ0]; norm_num; linarith)

/-- BPSK / QPSK specialization: when `γ ≤ 0`, noiseless recovery holds for
`K < (1 + μ) / (2 * μ)`. -/
theorem mad_recovery_bpsk_qpsk {K : ℕ} (hL : 0 < L) (hM : 0 < M) (mode : DecodeMode K L)
    (A : Matrix (Fin N) (Fin L) 𝕜) (constel : Fin M → 𝕜) (hA : HasUnitNormCols A)
    (hpsk : IsPSKConstel constel) (hγ : constelCoherence constel ≤ 0) {α : Fin K → Fin L}
    (hα : ModeValidSelection mode α) (mTrue : Fin K → Fin M) (hμ : 0 < A.colMutualCoherence)
    (hcond : (K : ℝ) < (1 + A.colMutualCoherence) / (2 * A.colMutualCoherence)) :
    let xTrue := sparseVec α (constel ∘ mTrue); let y := sseCodeword A α (constel ∘ mTrue)
    let out := madRun hL hM mode A constel y 0 ∅
    out.vec = xTrue ∧ out.codeword = y ∧ out.residual = 0 ∧
      out.support = Finset.univ.image α :=
  mad_recovery hL hM mode A constel hA hpsk hα mTrue hμ (lt_min hcond
    (lt_of_lt_of_le hcond (div_le_div_of_nonneg_right (by linarith) (by linarith))))

end RecoveryBody

/-- Exact algebraic identity for MUB recovery: `(1 + μ) / (2 * μ) = (1 + √N) / 2` when
`μ = 1 / √N`. -/
theorem mub_threshold_identity {N : ℕ} (hN : 0 < N) :
    let μ := 1 / Real.sqrt N
    (1 + μ) / (2 * μ) = (1 + Real.sqrt N) / 2 := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  field_simp [hs.ne']; ring

/-- Reindexing a matrix with unit-norm columns preserves `HasUnitNormCols`. -/
theorem hasUnitNormCols_reindex {N L : ℕ} {I J : Type*} [Fintype I] {𝕜 : Type*} [RCLike 𝕜]
    (Φ : Matrix I J 𝕜) (e₁ : I ≃ Fin N) (e₂ : J ≃ Fin L)
    (hΦ : ∀ j, ‖Matrix.frameCol Φ j‖ = 1) : HasUnitNormCols (Φ.reindex e₁ e₂) := by
  rw [hasUnitNormCols_def]
  intro j
  have hsq : ‖Matrix.frameCol (Φ.reindex e₁ e₂) j‖ ^ 2 =
      ‖Matrix.frameCol Φ (e₂.symm j)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Matrix.frameCol_apply, Matrix.reindex_apply]
    exact Equiv.sum_comp e₁.symm fun i ↦ ‖Φ i (e₂.symm j)‖ ^ 2
  nlinarith [hΦ (e₂.symm j), norm_nonneg (Matrix.frameCol (Φ.reindex e₁ e₂) j)]

/-- Reindexing rows and columns by equivalences preserves `Matrix.colMutualCoherence`. -/
theorem colMutualCoherence_reindex {I I' J J' : Type*} {𝕜 : Type*} [RCLike 𝕜]
    [Fintype I] [Fintype I'] (Φ : Matrix I J 𝕜) (e₁ : I ≃ I') (e₂ : J ≃ J') :
    (Φ.reindex e₁ e₂).colMutualCoherence = Φ.colMutualCoherence := by
  have hinner (j₁ j₂ : J') :
      ⟪Matrix.frameCol (Φ.reindex e₁ e₂) j₁, Matrix.frameCol (Φ.reindex e₁ e₂) j₂⟫_𝕜 =
        ⟪Matrix.frameCol Φ (e₂.symm j₁), Matrix.frameCol Φ (e₂.symm j₂)⟫_𝕜 := by
    simp only [PiLp.inner_apply, Matrix.frameCol_apply, Matrix.reindex_apply]
    exact Equiv.sum_comp e₁.symm fun i ↦ inner 𝕜 (Φ i (e₂.symm j₁)) (Φ i (e₂.symm j₂))
  have hnorm (j : J') :
      ‖Matrix.frameCol (Φ.reindex e₁ e₂) j‖ = ‖Matrix.frameCol Φ (e₂.symm j)‖ := by
    have h1 := hinner j j
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_pow, RCLike.ofReal_inj] at h1
    nlinarith [norm_nonneg (Matrix.frameCol (Φ.reindex e₁ e₂) j),
      norm_nonneg (Matrix.frameCol Φ (e₂.symm j))]
  refine le_antisymm ?_ ?_
  · rw [Matrix.colMutualCoherence_le_iff _ (Matrix.colMutualCoherence_nonneg Φ)]
    intro j₁ j₂ hj; rw [hinner, hnorm, hnorm]
    exact ((Matrix.colMutualCoherence_le_iff Φ (Matrix.colMutualCoherence_nonneg Φ)).mp le_rfl)
      _ _ (e₂.symm.injective.ne hj)
  · rw [Matrix.colMutualCoherence_le_iff _ (Matrix.colMutualCoherence_nonneg _)]
    intro j₁ j₂ hj
    have h1 := hinner (e₂ j₁) (e₂ j₂); have hn1 := hnorm (e₂ j₁); have hn2 := hnorm (e₂ j₂)
    simp only [Equiv.symm_apply_apply] at h1 hn1 hn2; rw [← h1, ← hn1, ← hn2]
    exact ((Matrix.colMutualCoherence_le_iff _ (Matrix.colMutualCoherence_nonneg _)).mp le_rfl)
      _ _ (e₂.injective.ne hj)

/-- Repaired MUB noiseless recovery corollary: for a stacked MUB dictionary with `2 ≤ |R|`
bases in dimension `N`, PSK with `γ ≤ 0`, and `K < (1 + √N) / 2`, MAD recovers perfectly. -/
theorem mad_recovery_mub {N L M K : ℕ} {R 𝕜 : Type*} [RCLike 𝕜] [Nontrivial R]
    (hN : 0 < N) (hL : 0 < L) (hM : 0 < M) (U : R → Matrix (Fin N) (Fin N) 𝕜)
    (hU : Matrix.IsMUBFamily U) (e : R × Fin N ≃ Fin L) (mode : DecodeMode K L)
    (constel : Fin M → 𝕜) (hpsk : IsPSKConstel constel) (hγ : constelCoherence constel ≤ 0)
    {α : Fin K → Fin L} (hα : ModeValidSelection mode α) (mTrue : Fin K → Fin M)
    (hcond : (K : ℝ) < (1 + Real.sqrt N) / 2) :
    let A := (Matrix.stackMUB U).reindex (Equiv.refl (Fin N)) e
    let xTrue := sparseVec α (constel ∘ mTrue); let y := sseCodeword A α (constel ∘ mTrue)
    let out := madRun hL hM mode A constel y 0 ∅
    out.vec = xTrue ∧ out.codeword = y ∧ out.residual = 0 ∧
      out.support = Finset.univ.image α := by
  classical have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let A := (Matrix.stackMUB U).reindex (Equiv.refl (Fin N)) e
  have hA : HasUnitNormCols A := hasUnitNormCols_reindex (Matrix.stackMUB U) (Equiv.refl _) e
    fun p ↦ by rw [Matrix.frameCol_stackMUB]; exact hU.norm_frameCol p.1 p.2
  have hcoh : A.colMutualCoherence = 1 / Real.sqrt N := by
    dsimp only [A]
    rw [colMutualCoherence_reindex, Matrix.colMutualCoherence_stackMUB hU, Fintype.card_fin]
  have hμ : 0 < A.colMutualCoherence := by rw [hcoh]; positivity
  have hcond' : (K : ℝ) < (1 + A.colMutualCoherence) / (2 * A.colMutualCoherence) := by
    rw [hcoh, mub_threshold_identity hN]; exact hcond
  exact mad_recovery_bpsk_qpsk hL hM mode A constel hA hpsk hγ hα mTrue hμ hcond'

end TheoremTwoRecovery


end Papers.arxiv_2303_13860
