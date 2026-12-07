module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daryl R. DeFord, Stewart N. Ethier, "Does
   the first-serving team have a structural advantage in pickleball?", arXiv:2303.02942,
   https://arxiv.org/abs/2303.02942v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02942.Defs

/-! # Shared Methodology, Rationality, and Transition Infrastructure (`arXiv:2303.02942`)
Shared lemmas for DeFord and Ethier (`arXiv:2303.02942v2`): score equivalence, rational and
symmetric-rational closure, binary-branch matrix equivariance/reachability (`canReach_step_of_pos`,
`canReach_one_of_pos_S`), invariant zero absorption, and Section 2's Methodology Lemma +
non-vacuous witness. Formalization notes: None. -/

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability PaperLib
open scoped BigOperators ENNReal Matrix PaperLib.Matrix

namespace Papers.arxiv_2303_02942

public section

section ScoreAndDomain

/-- Explicit equivalence `GameScore n ≃ (Fin n × Fin n) ⊕ Bool` for `1 ≤ n`. -/
def gameScoreEquiv {n : ℕ} (hn : 1 ≤ n) : GameScore n ≃ (Fin n × Fin n) ⊕ Bool where
  toFun s := if h : s.1.1.1 < n ∧ s.1.2.1 < n then Sum.inl (⟨s.1.1.1, h.1⟩, ⟨s.1.2.1, h.2⟩)
    else if s.1.2.1 = n then Sum.inr false else Sum.inr true
  invFun
    | Sum.inl (i, j) => GameScore.box i.1 j.1 i.2 j.2
    | Sum.inr false => GameScore.advB n
    | Sum.inr true => GameScore.advA n
  left_inv s := by
    have hvalid := s.2; dsimp only; split_ifs with h1 h2
    · apply GameScore.ext <;> rfl
    · rcases hvalid with ⟨ha, _⟩ | ⟨hA, hB⟩ | ⟨_, hB⟩
      · exact absurd ⟨ha, by omega⟩ h1
      · apply GameScore.ext <;> [exact hA.symm; exact hB.symm]
      · exact absurd h2 (by omega)
    · rcases hvalid with ⟨ha, hb⟩ | ⟨_, hB⟩ | ⟨hA, hB⟩
      · exact absurd ⟨ha, hb⟩ h1
      · exact absurd hB h2
      · apply GameScore.ext <;> [exact hA.symm; exact hB.symm]
  right_inv x := by
    rcases x with ⟨i, j⟩ | (_ | _)
    · dsimp only; split_ifs with h1 <;> first | rfl | exact absurd ⟨i.2, j.2⟩ h1
    · dsimp only; split_ifs with h1 h2
      · exact absurd h1.2 (Nat.lt_irrefl n)
      · rfl
      · exact absurd rfl h2
    · dsimp only; split_ifs with h1 h2
      · exact absurd h1.1 (Nat.lt_irrefl n)
      · exact absurd h2 (by change ¬ (n - 1 = n); omega)
      · rfl

/-- Exact transient score count `|GameScore n| = n ^ 2 + 2` for `1 ≤ n`. -/
theorem card_gameScore {n : ℕ} (hn : 1 ≤ n) : Fintype.card (GameScore n) = n ^ 2 + 2 := by
  rw [Fintype.card_congr (gameScoreEquiv hn), Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, sq]

/-- Advantage Team A `(n, n - 1)` and Advantage Team B `(n - 1, n)` are distinct for `1 ≤ n`. -/
theorem GameScore.advA_ne_advB {n : ℕ} (hn : 1 ≤ n) : GameScore.advA n ≠ GameScore.advB n := by
  intro h; have hA := congrArg GameScore.ptsA h; change n = n - 1 at hA; omega

/-- Characterization of `validParamDomain pA pB` as `[0, 1] × [0, 1] \ {(0, 0)}`. -/
theorem validParamDomain_iff_mem_Icc_ne_zero (pA pB : ℝ) :
    validParamDomain pA pB ↔
      pA ∈ Set.Icc (0 : ℝ) 1 ∧ pB ∈ Set.Icc (0 : ℝ) 1 ∧ (pA, pB) ≠ (0, 0) := by
  rw [validParamDomain_def]
  simp only [Set.mem_Icc, ne_eq, Prod.mk.injEq]
  refine ⟨fun ⟨hA0, hA1, hB0, hB1, hsum⟩ ↦
    ⟨⟨hA0, hA1⟩, ⟨hB0, hB1⟩, fun h ↦ by linarith [h.1, h.2]⟩, ?_⟩
  rintro ⟨⟨hA0, hA1⟩, ⟨hB0, hB1⟩, hne⟩
  refine ⟨hA0, hA1, hB0, hB1, ?_⟩
  by_contra! hle
  exact hne ⟨by linarith, by linarith⟩

end ScoreAndDomain

section RationalClosure

/-- Sum of two rational functions on `validParamDomain` is rational on `validParamDomain`. -/
theorem IsRationalOnValidDomain.add {f g : ℝ → ℝ → ℝ}
    (hf : IsRationalOnValidDomain f) (hg : IsRationalOnValidDomain g) :
    IsRationalOnValidDomain (fun pA pB ↦ f pA pB + g pA pB) := by
  rcases hf with ⟨n₁, d₁, h₁⟩; rcases hg with ⟨n₂, d₂, h₂⟩
  refine ⟨n₁ * d₂ + n₂ * d₁, d₁ * d₂, fun pA pB hp ↦ ?_⟩
  rcases h₁ pA pB hp with ⟨hd₁, hfeq⟩; rcases h₂ pA pB hp with ⟨hd₂, hgeq⟩
  refine ⟨by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_⟩
  simp only [map_add, map_mul]; rw [hfeq, hgeq, div_add_div _ _ hd₁ hd₂]; ring

/-- Difference of two rational functions on `validParamDomain` is rational on `validParamDomain`. -/
theorem IsRationalOnValidDomain.sub {f g : ℝ → ℝ → ℝ}
    (hf : IsRationalOnValidDomain f) (hg : IsRationalOnValidDomain g) :
    IsRationalOnValidDomain (fun pA pB ↦ f pA pB - g pA pB) := by
  rcases hf with ⟨n₁, d₁, h₁⟩; rcases hg with ⟨n₂, d₂, h₂⟩
  refine ⟨n₁ * d₂ - n₂ * d₁, d₁ * d₂, fun pA pB hp ↦ ?_⟩
  rcases h₁ pA pB hp with ⟨hd₁, hfeq⟩; rcases h₂ pA pB hp with ⟨hd₂, hgeq⟩
  refine ⟨by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_⟩
  simp only [map_sub, map_mul]; rw [hfeq, hgeq, div_sub_div _ _ hd₁ hd₂]; ring

/-- Product of two rational functions on `validParamDomain` is rational on `validParamDomain`. -/
theorem IsRationalOnValidDomain.mul {f g : ℝ → ℝ → ℝ}
    (hf : IsRationalOnValidDomain f) (hg : IsRationalOnValidDomain g) :
    IsRationalOnValidDomain (fun pA pB ↦ f pA pB * g pA pB) := by
  rcases hf with ⟨n₁, d₁, h₁⟩; rcases hg with ⟨n₂, d₂, h₂⟩
  refine ⟨n₁ * n₂, d₁ * d₂, fun pA pB hp ↦ ?_⟩
  rcases h₁ pA pB hp with ⟨hd₁, hfeq⟩; rcases h₂ pA pB hp with ⟨hd₂, hgeq⟩
  refine ⟨by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_⟩
  simp only [map_mul]; rw [hfeq, hgeq, div_mul_div_comm]

/-- Scaling a rational function on `validParamDomain` by `1 / 2` preserves rationality. -/
theorem IsRationalOnValidDomain.half_mul {f : ℝ → ℝ → ℝ} (hf : IsRationalOnValidDomain f) :
    IsRationalOnValidDomain (fun pA pB ↦ (1 / 2 : ℝ) * f pA pB) := by
  have hconst : IsRationalOnValidDomain (fun _ _ ↦ (1 / 2 : ℝ)) :=
    ⟨MvPolynomial.C 1, MvPolynomial.C 2, fun _ _ _ ↦ ⟨by norm_num, by simp⟩⟩
  simpa using hconst.mul hf

/-- Every symmetric rational function on `validParamDomain` admits a representation `num / den`
where both `num` and `den` are invariant under `MvPolynomial.rename (Equiv.swap 0 1)` and `den`
does not vanish on `validParamDomain`. -/
theorem IsSymmetricRationalOn.exists_symmetric_polynomials {f : ℝ → ℝ → ℝ}
    (hf : IsSymmetricRationalOn f) :
    ∃ num den : MvPolynomial (Fin 2) ℝ,
      MvPolynomial.rename (Equiv.swap 0 1) num = num ∧
      MvPolynomial.rename (Equiv.swap 0 1) den = den ∧
      ∀ pA pB : ℝ, validParamDomain pA pB →
        MvPolynomial.eval ![pA, pB] den ≠ 0 ∧
          f pA pB = MvPolynomial.eval ![pA, pB] num / MvPolynomial.eval ![pA, pB] den := by
  rcases hf with ⟨⟨P, Q, hPQ⟩, hsymm⟩
  let σ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
  have hcomp : (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = id := by
    funext i; fin_cases i <;> rfl
  have hσ (R : MvPolynomial (Fin 2) ℝ) :
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (σ R) = R := by
    dsimp only [σ]; rw [MvPolynomial.rename_rename, hcomp, MvPolynomial.rename_id]; rfl
  refine ⟨P * σ Q + σ P * Q, (2 : MvPolynomial (Fin 2) ℝ) * (Q * σ Q), ?_, ?_, ?_⟩
  · simp only [map_add, map_mul, hσ]; ring
  · simp only [map_mul, map_ofNat, hσ]; ring
  · intro pA pB hp
    have hvec : ![pA, pB] ∘ Equiv.swap (0 : Fin 2) 1 = ![pB, pA] := by
      funext i; fin_cases i <;> rfl
    have heval (R : MvPolynomial (Fin 2) ℝ) :
        MvPolynomial.eval ![pA, pB] (σ R) = MvPolynomial.eval ![pB, pA] R := by
      dsimp only [σ]; rw [MvPolynomial.eval_rename, hvec]
    obtain ⟨hQ1, hf1⟩ := hPQ pA pB hp
    obtain ⟨hQ2, hf2⟩ := hPQ pB pA hp.swap
    have hden : MvPolynomial.eval ![pA, pB] ((2 : MvPolynomial (Fin 2) ℝ) * (Q * σ Q)) ≠ 0 := by
      simp only [map_mul, map_ofNat, heval]
      exact mul_ne_zero (by norm_num) (mul_ne_zero hQ1 hQ2)
    refine ⟨hden, ?_⟩
    simp only [map_add, map_mul, map_ofNat, heval]
    have hcross : MvPolynomial.eval ![pA, pB] P * MvPolynomial.eval ![pB, pA] Q =
        MvPolynomial.eval ![pB, pA] P * MvPolynomial.eval ![pA, pB] Q := by
      have h12 : MvPolynomial.eval ![pA, pB] P / MvPolynomial.eval ![pA, pB] Q =
          MvPolynomial.eval ![pB, pA] P / MvPolynomial.eval ![pB, pA] Q := by
        rw [← hf1, ← hf2, hsymm pA pB hp]
      field_simp at h12
      exact h12.trans (mul_comm _ _)
    rw [hf1, ← hcross]
    field_simp
    ring

end RationalClosure

section TwoBranchMatrices

/-- Mapping a binary-branch matrix under a ring homomorphism pushes forward `serveProb`. -/
theorem twoBranchQ_map {τ R S : Type*} [DecidableEq τ] [CommRing R] [CommRing S]
    (φ : R →+* S) (serveProb : τ → R) (stepWin stepLose : τ → τ ⊕ Outcome) :
    (twoBranchQ serveProb stepWin stepLose).map φ =
      twoBranchQ (fun x ↦ φ (serveProb x)) stepWin stepLose := by
  ext x y; simp only [Matrix.map_apply, twoBranchQ_apply]
  split_ifs <;> simp [map_sub, map_one, map_zero]

/-- Mapping a binary-branch absorption matrix under a ring homomorphism pushes forward
`serveProb`. -/
theorem twoBranchS_map {τ R S : Type*} [DecidableEq τ] [CommRing R] [CommRing S]
    (φ : R →+* S) (serveProb : τ → R) (stepWin stepLose : τ → τ ⊕ Outcome) :
    (twoBranchS serveProb stepWin stepLose).map φ =
      twoBranchS (fun x ↦ φ (serveProb x)) stepWin stepLose := by
  ext x a; simp only [Matrix.map_apply, twoBranchS_apply]
  split_ifs <;> simp [map_sub, map_one, map_zero]

/-- Conjugation equivariance of `twoBranchQ` under equivalences `e : τ ≃ τ` and
`f : Outcome ≃ Outcome`. -/
theorem twoBranchQ_submatrix {τ R : Type*} [DecidableEq τ] [CommRing R]
    (e : τ ≃ τ) (f : Outcome ≃ Outcome) (p₁ p₂ : τ → R) (w l : τ → τ ⊕ Outcome)
    (hw : ∀ x, w (e x) = Sum.map e f (w x)) (hl : ∀ x, l (e x) = Sum.map e f (l x))
    (hp : ∀ x, p₂ x = p₁ (e x)) :
    (twoBranchQ p₁ w l).submatrix e e = twoBranchQ p₂ w l := by
  ext x y
  simp only [Matrix.submatrix_apply, twoBranchQ_apply, hw x, hl x, hp x]
  have heq_w : (Sum.inl (e y) = Sum.map e f (w x)) ↔ (Sum.inl y = w x) := by
    cases w x <;> simp [e.injective.eq_iff]
  have heq_l : (Sum.inl (e y) = Sum.map e f (l x)) ↔ (Sum.inl y = l x) := by
    cases l x <;> simp [e.injective.eq_iff]
  rw [ite_congr (propext heq_w) (fun _ ↦ rfl)
    (fun _ ↦ ite_congr (propext heq_l) (fun _ ↦ rfl) (fun _ ↦ rfl))]

/-- Conjugation equivariance of `twoBranchS` under equivalences `e : τ ≃ τ` and
`f : Outcome ≃ Outcome`. -/
theorem twoBranchS_submatrix {τ R : Type*} [DecidableEq τ] [CommRing R]
    (e : τ ≃ τ) (f : Outcome ≃ Outcome) (p₁ p₂ : τ → R) (w l : τ → τ ⊕ Outcome)
    (hw : ∀ x, w (e x) = Sum.map e f (w x)) (hl : ∀ x, l (e x) = Sum.map e f (l x))
    (hp : ∀ x, p₂ x = p₁ (e x)) :
    (twoBranchS p₁ w l).submatrix e f = twoBranchS p₂ w l := by
  ext x a
  simp only [Matrix.submatrix_apply, twoBranchS_apply, hw x, hl x, hp x]
  have heq_w : (Sum.inr (f a) = Sum.map e f (w x)) ↔ (Sum.inr a = w x) := by
    cases w x <;> simp [f.injective.eq_iff]
  have heq_l : (Sum.inr (f a) = Sum.map e f (l x)) ↔ (Sum.inr a = l x) := by
    cases l x <;> simp [f.injective.eq_iff]
  rw [ite_congr (propext heq_w) (fun _ ↦ rfl)
    (fun _ ↦ ite_congr (propext heq_l) (fun _ ↦ rfl) (fun _ ↦ rfl))]

/-- Entry of `twoBranchQ` along a transient winning-rally transition `stepWin x = Sum.inl y`. -/
theorem twoBranchQ_of_winTarget {τ R : Type*} [DecidableEq τ] [CommRing R]
    {serveProb : τ → R} {stepWin stepLose : τ → τ ⊕ Outcome}
    {x y : τ} (h : stepWin x = Sum.inl y) :
    twoBranchQ serveProb stepWin stepLose x y = serveProb x := by
  simp [twoBranchQ_apply, h]

/-- Entry of `twoBranchS` along an absorbing winning-rally transition `stepWin x = Sum.inr a`. -/
theorem twoBranchS_of_winTarget {τ R : Type*} [DecidableEq τ] [CommRing R]
    {serveProb : τ → R} {stepWin stepLose : τ → τ ⊕ Outcome}
    {x : τ} {a : Outcome} (h : stepWin x = Sum.inr a) :
    twoBranchS serveProb stepWin stepLose x a = serveProb x := by
  simp [twoBranchS_apply, h]

/-- Entry of `twoBranchQ` along a transient losing-rally transition when `stepWin x ≠ stepLose x`.
-/
theorem twoBranchQ_of_loseTarget {τ R : Type*} [DecidableEq τ] [CommRing R]
    {serveProb : τ → R} {stepWin stepLose : τ → τ ⊕ Outcome}
    {x y : τ} (hl : stepLose x = Sum.inl y) (hne : stepWin x ≠ stepLose x) :
    twoBranchQ serveProb stepWin stepLose x y = 1 - serveProb x := by
  have hne' : Sum.inl y ≠ stepWin x := fun heq ↦ hne (heq.symm.trans hl.symm)
  rw [twoBranchQ_apply, hl]; simp [hne']

/-- Entries of `twoBranchQ` and `twoBranchS` vanish outside `stepWin x` and `stepLose x`. -/
theorem twoBranch_eq_zero_of_ne {τ R : Type*} [DecidableEq τ] [CommRing R]
    {serveProb : τ → R} {stepWin stepLose : τ → τ ⊕ Outcome} {x : τ} :
    (∀ y : τ, Sum.inl y ≠ stepWin x → Sum.inl y ≠ stepLose x →
      twoBranchQ serveProb stepWin stepLose x y = 0) ∧
    (∀ a : Outcome, Sum.inr a ≠ stepWin x → Sum.inr a ≠ stepLose x →
      twoBranchS serveProb stepWin stepLose x a = 0) :=
  ⟨fun y hyw hyl ↦ by simp [twoBranchQ_apply, hyw, hyl],
    fun a haw hal ↦ by simp [twoBranchS_apply, haw, hal]⟩

/-- Any binary-branch transition pair with distinct targets and probabilities in `[0, 1]` defines a
row-stochastic absorbing block matrix. -/
theorem isStochasticMatrix_fromBlocks_twoBranch {τ : Type*} [Fintype τ] [DecidableEq τ]
    (p : τ → ℝ) (w l : τ → τ ⊕ Outcome)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) (hne : ∀ x, w x ≠ l x) :
    IsStochasticMatrix
      (Matrix.fromBlocks (twoBranchQ p w l) (twoBranchS p w l)
        (0 : Matrix Outcome τ ℝ) (1 : Matrix Outcome Outcome ℝ)) := by
  rw [Matrix.isStochasticMatrix_fromBlocks_iff]
  refine ⟨fun x y ↦ ?_, fun x a ↦ ?_, fun x ↦ ?_⟩
  · simp only [twoBranchQ_apply]; split_ifs <;> first | exact hp0 x | linarith [hp1 x]
  · simp only [twoBranchS_apply]; split_ifs <;> first | exact hp0 x | linarith [hp1 x]
  · let g : τ ⊕ Outcome → ℝ := fun z ↦
      if z = w x then p x else if z = l x then 1 - p x else 0
    have hsum_eq :
        ∑ y : τ, twoBranchQ p w l x y + ∑ a : Outcome, twoBranchS p w l x a =
          ∑ z : τ ⊕ Outcome, g z := by
      rw [Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun y _ ↦ ?_)
          (Finset.sum_congr rfl fun a _ ↦ ?_)
      · simp only [twoBranchQ_apply, g, eq_comm]
      · simp only [twoBranchS_apply, g, eq_comm]
    rw [hsum_eq]
    have hgi (z : τ ⊕ Outcome) :
        g z = (if z = w x then p x else 0) + (if z = l x then 1 - p x else 0) := by
      dsimp only [g]
      split_ifs with h1 h2 <;> first | exact absurd (h1.symm.trans h2) (hne x) | ring
    simp_rw [hgi, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

end TwoBranchMatrices

section ReachabilityAndEquivariance

/-- Inductive step for finite-step reachability in a nonnegative block matrix. -/
theorem canReach_step_of_pos {τ α : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype α] [DecidableEq α]
    {Q : Matrix τ τ ℝ} {S : Matrix τ α ℝ}
    (hQ : ∀ i j, 0 ≤ Q i j) (hS : ∀ i a, 0 ≤ S i a)
    {x y : τ} {m : ℕ} {a : α} (hxy : 0 < Q x y)
    (hm : 0 < ((Matrix.fromBlocks Q S (0 : Matrix α τ ℝ) (1 : Matrix α α ℝ)) ^ m)
      (Sum.inl y) (Sum.inr a)) :
    0 < ((Matrix.fromBlocks Q S (0 : Matrix α τ ℝ) (1 : Matrix α α ℝ)) ^ (m + 1))
      (Sum.inl x) (Sum.inr a) := by
  have hpow_nonneg (k : ℕ) (u v : τ ⊕ α) :
      0 ≤ ((Matrix.fromBlocks Q S (0 : Matrix α τ ℝ) (1 : Matrix α α ℝ)) ^ k) u v := by
    induction k generalizing u v with
    | zero => simp [Matrix.one_apply]; split_ifs <;> norm_num
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_nonneg fun z _ ↦ mul_nonneg (ih u z) ?_
      rcases z with z' | b' <;> rcases v with v' | b
      · exact hQ z' v'
      · exact hS z' b
      · simp [Matrix.fromBlocks_apply₂₁]
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]; split_ifs <;> norm_num
  rw [pow_succ', Matrix.mul_apply]
  refine Finset.sum_pos' (fun z _ ↦ mul_nonneg ?_ (hpow_nonneg m z (Sum.inr a)))
    ⟨Sum.inl y, Finset.mem_univ _, mul_pos hxy hm⟩
  rcases z with z | b <;> [exact hQ x z; exact hS x b]

/-- One-step absorption reachability directly from `0 < S x a`. -/
theorem canReach_one_of_pos_S {τ α : Type*} [DecidableEq α]
    {Q : Matrix τ τ ℝ} {S : Matrix τ α ℝ} {x : τ} {a : α} (h : 0 < S x a)
    [Fintype τ] [DecidableEq τ] [Fintype α] :
    0 < ((Matrix.fromBlocks Q S (0 : Matrix α τ ℝ) (1 : Matrix α α ℝ)) ^ 1)
      (Sum.inl x) (Sum.inr a) := by
  simpa [Matrix.fromBlocks_pow] using h

/-- Powers commute with symmetric `Equiv` conjugation on square matrices. -/
theorem submatrix_pow_equiv {τ R : Type*} [Fintype τ] [DecidableEq τ] [Semiring R]
    (e : τ ≃ τ) (Q : Matrix τ τ R) (m : ℕ) :
    (Q.submatrix e e) ^ m = (Q ^ m).submatrix e e := by
  induction m with
  | zero => simp [Matrix.submatrix_one_equiv]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ, ← Matrix.submatrix_mul _ _ _ _ _ e.bijective]

/-- Equivariance of block matrix powers under transient and absorbing equivalences. -/
theorem fromBlocks_pow_submatrix {τ α : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype α] [DecidableEq α] (e : τ ≃ τ) (f : α ≃ α)
    (Q : Matrix τ τ ℝ) (S : Matrix τ α ℝ) (m : ℕ) (x : τ) (a : α) :
    ((Matrix.fromBlocks (Q.submatrix e e) (S.submatrix e f)
        (0 : Matrix α τ ℝ) (1 : Matrix α α ℝ)) ^ m) (Sum.inl x) (Sum.inr a) =
      ((Matrix.fromBlocks Q S (0 : Matrix α τ ℝ) (1 : Matrix α α ℝ)) ^ m)
        (Sum.inl (e x)) (Sum.inr (f a)) := by
  rw [Matrix.fromBlocks_pow, Matrix.fromBlocks_pow]
  change ((∑ k ∈ Finset.range m, (Q.submatrix e e) ^ k) * S.submatrix e f) x a =
    ((∑ k ∈ Finset.range m, Q ^ k) * S) (e x) (f a)
  have hsum : ∑ k ∈ Finset.range m, (Q.submatrix e e) ^ k =
      (∑ k ∈ Finset.range m, Q ^ k).submatrix e e := by
    ext u v; simp only [Matrix.sum_apply, Matrix.submatrix_apply, submatrix_pow_equiv]
  rw [hsum, ← Matrix.submatrix_mul _ _ _ _ _ e.bijective]; rfl

/-- If `P_inv : τ → Prop` is closed under positive transitions of `Q` and `S u a = 0` for all
`u` satisfying `P_inv`, then `((1 - Q)⁻¹ * S) u a = 0` for all `u` satisfying `P_inv`. -/
theorem inv_one_sub_mul_eq_zero_of_invariant {τ α : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype α] [DecidableEq α] {Q : Matrix τ τ ℝ} {S : Matrix τ α ℝ}
    (h : Matrix.IsAbsorbingBlock Q S) (P_inv : τ → Prop)
    (hclosed : ∀ u v : τ, P_inv u → 0 < Q u v → P_inv v)
    {a : α} (hS : ∀ u : τ, P_inv u → S u a = 0) {u : τ} (hu : P_inv u) :
    ((1 - Q)⁻¹ * S) u a = 0 := by
  have hpow : ∀ k : ℕ, ∀ x y : τ, P_inv x → 0 < (Q ^ k) x y → P_inv y := by
    intro k
    induction k with
    | zero =>
      intro x y hx hpos
      simp only [pow_zero, Matrix.one_apply] at hpos
      split_ifs at hpos with hxy <;> first | exact hxy ▸ hx | linarith
    | succ k ih =>
      intro x y hx hpos
      rw [pow_succ, Matrix.mul_apply] at hpos
      have hnn : ∀ w ∈ (Finset.univ : Finset τ), 0 ≤ (Q ^ k) x w * Q w y := fun w _ ↦
        mul_nonneg (h.pow_q_nonneg k x w) (h.q_nonneg w y)
      obtain ⟨w, _, hw⟩ := (Finset.sum_pos_iff_of_nonneg hnn).mp hpos
      exact hclosed w y (ih x w hx (pos_of_mul_pos_left hw (h.q_nonneg w y)))
        (pos_of_mul_pos_right hw (h.pow_q_nonneg k x w))
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases hv : P_inv v
  · rw [hS v hv, mul_zero]
  · have hq0 : ∀ k : ℕ, (Q ^ k) u v = 0 := fun k ↦
      le_antisymm (not_lt.mp fun hpos ↦ hv (hpow k u v hu hpos)) (h.pow_q_nonneg k u v)
    rw [h.inv_one_sub_apply_eq_tsum u v]; simp [hq0]

/-- Equivalence equivariance of the expected absorption-time vector `(1 - Q)⁻¹ *ᵥ 1`. -/
theorem inv_one_sub_mulVec_one_equiv {τ τ' : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype τ'] [DecidableEq τ'] (e : τ' ≃ τ) {Q : Matrix τ τ ℝ} (hQ : IsUnit (1 - Q)) :
    ((1 - Q.submatrix e e)⁻¹ *ᵥ (1 : τ' → ℝ)) = ((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ)) ∘ e := by
  rw [Matrix.inv_one_sub_equiv e hQ]
  ext x
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.one_apply, mul_one,
    Function.comp_apply]
  exact Fintype.sum_equiv e _ (fun z ↦ (1 - Q)⁻¹ (e x) z) (fun _ ↦ rfl)

/-- Equivalence equivariance of the second-moment absorption-time vector
`((2 : ℝ) • (1 - Q)⁻¹ - 1) *ᵥ ((1 - Q)⁻¹ *ᵥ 1)`. -/
theorem secondMoment_equiv {τ τ' : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype τ'] [DecidableEq τ'] (e : τ' ≃ τ) {Q : Matrix τ τ ℝ} (hQ : IsUnit (1 - Q)) :
    (((2 : ℝ) • (1 - Q.submatrix e e)⁻¹ - 1) *ᵥ
        ((1 - Q.submatrix e e)⁻¹ *ᵥ (1 : τ' → ℝ))) =
      (((2 : ℝ) • (1 - Q)⁻¹ - 1) *ᵥ ((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ))) ∘ e := by
  rw [inv_one_sub_mulVec_one_equiv e hQ, Matrix.inv_one_sub_equiv e hQ]
  ext x
  change ∑ y : τ', (((2 : ℝ) • (1 - Q)⁻¹.submatrix e e - 1) x y) *
      ((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ)) (e y) =
    ∑ z : τ, (((2 : ℝ) • (1 - Q)⁻¹ - 1) (e x) z) *
      ((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ)) z
  refine Fintype.sum_equiv e _ _ fun y ↦ ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply,
    Matrix.one_apply, e.injective.eq_iff]

end ReachabilityAndEquivariance

section MethodologySection2

/-- `coinTossInit iA iB` is a valid probability distribution on `τ`. -/
theorem isProbDist_coinTossInit {τ : Type*} [Fintype τ] [DecidableEq τ] (iA iB : τ) :
    IsProbDist (coinTossInit iA iB) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ by simp only [coinTossInit_apply]; split_ifs <;> norm_num, ?_⟩
  simp only [coinTossInit_apply, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  norm_num

/-- Sum weighted against `coinTossInit iA iB` equals the symmetric average `(f iA + f iB) / 2`. -/
theorem sum_coinTossInit_mul {τ : Type*} [Fintype τ] [DecidableEq τ] (iA iB : τ) (f : τ → ℝ) :
    ∑ x : τ, coinTossInit iA iB x * f x = (f iA + f iB) / 2 := by
  have hterm (x : τ) :
      coinTossInit iA iB x * f x =
        (if x = iA then (1 / 2 : ℝ) * f iA else 0) +
          (if x = iB then (1 / 2 : ℝ) * f iB else 0) := by
    simp only [coinTossInit_apply]; split_ifs with h1 h2 <;> subst_vars <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **Section 2 Methodology Lemma** (Kemeny and Snell, 1976, Theorems 3.3.7 and 3.3.5) on `τ`. -/
theorem methodology_absorption {τ α : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype α] [DecidableEq α] [MeasurableSpace (τ ⊕ α)] [MeasurableSingletonClass (τ ⊕ α)]
    {Q : Matrix τ τ ℝ} {S : Matrix τ α ℝ} (h : Matrix.IsAbsorbingBlock Q S)
    (i : τ) (a : α) :
    IsUnit (1 - Q) ∧
      (markovChainLaw (Measure.dirac (Sum.inl i)) (Matrix.IsAbsorbingBlock.toKernel h)).real
          {ω : ℕ → τ ⊕ α | ∃ N : ℕ, ∀ n ≥ N, ω n = Sum.inr a} = ((1 - Q)⁻¹ * S) i a ∧
      (∫ ω, (ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) (Set.range Sum.inr) 0 ω)).toReal
          ∂markovChainLaw (Measure.dirac (Sum.inl i)) (Matrix.IsAbsorbingBlock.toKernel h) =
        ((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ)) i) ∧
      (Var[fun ω : ℕ → τ ⊕ α ↦
          (ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) (Set.range Sum.inr) 0 ω)).toReal;
          markovChainLaw (Measure.dirac (Sum.inl i)) (Matrix.IsAbsorbingBlock.toKernel h)] =
        (((2 : ℝ) • (1 - Q)⁻¹ - 1) *ᵥ ((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ))) i -
          (((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ)) i) ^ 2) :=
  ⟨h.isUnit_one_sub, Matrix.IsAbsorbingBlock.markovChainLaw_eventually_eq_inr_real h i a,
    Matrix.IsAbsorbingBlock.integral_hittingAfter_toReal h i,
    Matrix.IsAbsorbingBlock.variance_hittingAfter_toReal h i⟩

/-- Literal `(m + 2)`-state (`Fin m` transient, `Fin 2` absorbing) Section 2 Methodology Lemma. -/
theorem methodology_absorption_fin2 (m : ℕ)
    {Q : Matrix (Fin m) (Fin m) ℝ} {S : Matrix (Fin m) (Fin 2) ℝ}
    (h : Matrix.IsAbsorbingBlock Q S) (i : Fin m) :
    IsUnit (1 - Q) ∧
      (markovChainLaw (Measure.dirac (Sum.inl i)) (Matrix.IsAbsorbingBlock.toKernel h)).real
          {ω : ℕ → Fin m ⊕ Fin 2 | ∃ N : ℕ, ∀ n ≥ N, ω n = Sum.inr 0} = ((1 - Q)⁻¹ * S) i 0 ∧
      (∫ ω, (ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) (Set.range Sum.inr) 0 ω)).toReal
          ∂markovChainLaw (Measure.dirac (Sum.inl i)) (Matrix.IsAbsorbingBlock.toKernel h) =
        ((1 - Q)⁻¹ *ᵥ (1 : Fin m → ℝ)) i) ∧
      (Var[fun ω : ℕ → Fin m ⊕ Fin 2 ↦
          (ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) (Set.range Sum.inr) 0 ω)).toReal;
          markovChainLaw (Measure.dirac (Sum.inl i)) (Matrix.IsAbsorbingBlock.toKernel h)] =
        (((2 : ℝ) • (1 - Q)⁻¹ - 1) *ᵥ ((1 - Q)⁻¹ *ᵥ (1 : Fin m → ℝ))) i -
          (((1 - Q)⁻¹ *ᵥ (1 : Fin m → ℝ)) i) ^ 2) :=
  methodology_absorption h i 0

/-- Initial-distribution generalization of Section 2's Methodology Lemma for `π : τ → ℝ`. -/
theorem methodology_absorption_dist {τ α : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype α] [DecidableEq α] [MeasurableSpace (τ ⊕ α)] [MeasurableSingletonClass (τ ⊕ α)]
    {Q : Matrix τ τ ℝ} {S : Matrix τ α ℝ} (h : Matrix.IsAbsorbingBlock Q S)
    (π : τ → ℝ) (hπ : IsProbDist π) (a : α) :
    IsUnit (1 - Q) ∧
      (markovChainLaw (Matrix.transientInitMeasure π hπ)
          (Matrix.IsAbsorbingBlock.toKernel h)).real
          {ω : ℕ → τ ⊕ α | ∃ N : ℕ, ∀ n ≥ N, ω n = Sum.inr a} =
        ∑ i : τ, π i * ((1 - Q)⁻¹ * S) i a ∧
      (∫ ω, (ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) (Set.range Sum.inr) 0 ω)).toReal
          ∂markovChainLaw (Matrix.transientInitMeasure π hπ)
            (Matrix.IsAbsorbingBlock.toKernel h) =
        ∑ i : τ, π i * ((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ)) i) ∧
      (Var[fun ω : ℕ → τ ⊕ α ↦
          (ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) (Set.range Sum.inr) 0 ω)).toReal;
          markovChainLaw (Matrix.transientInitMeasure π hπ)
            (Matrix.IsAbsorbingBlock.toKernel h)] =
        (∑ i : τ, π i * (((2 : ℝ) • (1 - Q)⁻¹ - 1) *ᵥ ((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ))) i) -
          (∑ i : τ, π i * ((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ)) i) ^ 2) :=
  ⟨h.isUnit_one_sub,
    Matrix.IsAbsorbingBlock.markovChainLaw_eventually_eq_inr_real_of_probDist h π hπ a,
    Matrix.IsAbsorbingBlock.integral_hittingAfter_toReal_of_probDist h π hπ,
    Matrix.IsAbsorbingBlock.variance_hittingAfter_toReal_of_probDist h π hπ⟩

/-- Section 2 Methodology Lemma from explicit block stochasticity and
finite-step absorption reachability. -/
theorem methodology_lemma_fromBlocks {τ α : Type*} [Fintype τ] [DecidableEq τ]
    [Fintype α] [DecidableEq α] [MeasurableSpace (τ ⊕ α)] [MeasurableSingletonClass (τ ⊕ α)]
    {Q : Matrix τ τ ℝ} {S : Matrix τ α ℝ}
    (hStoch : IsStochasticMatrix
      (Matrix.fromBlocks Q S (0 : Matrix α τ ℝ) (1 : Matrix α α ℝ)))
    (hReach : ∀ i : τ, ∃ m : ℕ, 0 < m ∧ ∃ a : α,
      0 < ((Matrix.fromBlocks Q S (0 : Matrix α τ ℝ) (1 : Matrix α α ℝ)) ^ m)
        (Sum.inl i) (Sum.inr a))
    (i : τ) (a : α) :
    let κ := Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hStoch)
    IsUnit (1 - Q) ∧
      (markovChainLaw (Measure.dirac (Sum.inl i)) κ).real
          {ω : ℕ → τ ⊕ α | ∃ N : ℕ, ∀ n ≥ N, ω n = Sum.inr a} = ((1 - Q)⁻¹ * S) i a ∧
      (∫ ω, (ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) (Set.range Sum.inr) 0 ω)).toReal
          ∂markovChainLaw (Measure.dirac (Sum.inl i)) κ =
        ((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ)) i) ∧
      (Var[fun ω : ℕ → τ ⊕ α ↦
          (ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) (Set.range Sum.inr) 0 ω)).toReal;
          markovChainLaw (Measure.dirac (Sum.inl i)) κ] =
        (((2 : ℝ) • (1 - Q)⁻¹ - 1) *ᵥ ((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ))) i -
          (((1 - Q)⁻¹ *ᵥ (1 : τ → ℝ)) i) ^ 2) :=
  methodology_absorption ((Matrix.isAbsorbingBlock_iff_exists_pos_pow Q S).mpr ⟨hStoch, hReach⟩) i a

/-- Unconditional non-degenerate witness for the Section 2 Methodology Lemma on `Fin 2`. -/
theorem methodology_nonvacuous_witness :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
      (h : Matrix.IsAbsorbingBlock Q S),
      IsUnit (1 - Q) ∧
        (markovChainLaw
            (Matrix.transientInitMeasure (coinTossInit (0 : Fin 2) 1)
              (isProbDist_coinTossInit 0 1))
            (Matrix.IsAbsorbingBlock.toKernel h)).real
          {ω : ℕ → Fin 2 ⊕ Fin 2 | ∃ N : ℕ, ∀ n ≥ N, ω n = Sum.inr 0} = 1 / 2 ∧
        (∫ ω, (ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) (Set.range Sum.inr) 0 ω)).toReal
            ∂markovChainLaw
              (Matrix.transientInitMeasure (coinTossInit (0 : Fin 2) 1)
                (isProbDist_coinTossInit 0 1))
              (Matrix.IsAbsorbingBlock.toKernel h) = 2) ∧
        Var[fun ω : ℕ → Fin 2 ⊕ Fin 2 ↦
            (ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) (Set.range Sum.inr) 0 ω)).toReal;
            markovChainLaw
              (Matrix.transientInitMeasure (coinTossInit (0 : Fin 2) 1)
                (isProbDist_coinTossInit 0 1))
              (Matrix.IsAbsorbingBlock.toKernel h)] = 2 := by
  refine ⟨Matrix.gamblerRuinQ, Matrix.gamblerRuinS, Matrix.isAbsorbingBlock_gamblerRuin,
    Matrix.isAbsorbingBlock_gamblerRuin.isUnit_one_sub, ?_⟩
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hπ : IsProbDist π := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by norm_num⟩
  have hmeas :
      Matrix.transientInitMeasure (α := Fin 2) (coinTossInit (0 : Fin 2) 1)
          (isProbDist_coinTossInit 0 1) =
        Matrix.transientInitMeasure (α := Fin 2) π hπ := by
    refine Measure.ext_iff_singleton.mpr fun x ↦ ?_
    rcases x with i | a
    · rw [Matrix.transientInitMeasure_apply_inl, Matrix.transientInitMeasure_apply_inl]
      fin_cases i <;> simp [π]
    · rw [Matrix.transientInitMeasure_apply_inr, Matrix.transientInitMeasure_apply_inr]
  rw [hmeas]
  exact Matrix.gamblerRuin_absorption_variance

end MethodologySection2

end

end Papers.arxiv_2303_02942
