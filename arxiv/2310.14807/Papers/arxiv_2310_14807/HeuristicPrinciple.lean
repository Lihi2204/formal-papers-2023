module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Salehi, "On Chaitin's Heuristic
   Principle and Halting Probability", arXiv:2310.14807, https://arxiv.org/abs/2310.14807.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14807.Defs
public import PaperLib.Computability.KolmogorovComplexity.Kraft
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Part I: Chaitin's Heuristic Principle, Finite Weightings, and Infinite-Series Weightings

Formalization of Part I (§1, §2.2, §3, and §3.1 `thm:onwdash`) of Saeed Salehi,
*On Chaitin's Heuristic Principle and Halting Probability* (`arXiv:2310.14807v8`).

## Main results
- §1 (`prop:nohp`): failure of Kolmogorov-style complexities with finite sublevel sets
  (`not_satisfiesHP_of_finite_sublevel`, instantiated on `Computability.plainComplexity` and
  `Computability.prefixComplexity`) and failure of Calude–Jürgensen's `δ`-complexity
  (`not_satisfiesHP_delta_botImp`, `not_satisfiesHP_delta_impTop`, instantiated concretely on
  `Computability.prefixComplexity` via an injective prefix-respecting encoding of
  `Language.empty.Sentence`, with unboundedness of `δ` proved from Kraft's inequality under
  standard Lean axioms).
- §2 & §2.2 (`thm:m`, `thm:wv`, `prop:3,5`): constant, propositional evaluation, first-order
  model, tautological/inconsistency, reference-theory (`weightLower`, `weightUpper`), and
  three-, four-, and five-valued weightings satisfy `HP`, with exact-value witnesses attaining all
  values.
- §3 (`prop:sigma`, `lem`, `rem0`, `thm:wdash`): impossibility of `HP⁻¹` for real-valued
  weightings, deductive-closure and `sigmaSeq` characterizations, eventual-constancy lemma,
  Chaitin's characteristic constant and impossibility of integer-valued `HP + EP` weightings,
  and proof that `weightV` satisfies `HP + EP`.
- §3.1 (`thm:onwdash`): generalized series weighting `weightVAB` satisfies `HP + EP`, geometric
  fast-convergence examples, `(0, 1)` range theorem (e.g. `a = 2, b = 4, c = 7`), and the `> 1`
  witness (e.g. `a = 8, b = 16, c = 7`).

## Source correspondence
- `prop:nohp`, `thm:m`, `def:botop`, `def:wv`, `thm:wv`, `prop:3,5`, `prop:sigma`, `lem`,
  `rem0`, `thm:wdash`, `thm:onwdash` in `arxiv-CHP+Omega-zml.tex`
  (`arXiv:2310.14807v8`).
-/

public section

namespace Papers.arxiv_2310_14807

open FirstOrder FirstOrder.Language PropositionalLogic Computability

/-! ### Auxiliary Model Constructions and Infinitely Many Tautologies/Contradictions -/

section AuxModels

universe u v w

variable {L : Language.{u, v}}

private lemma realize_of_provable {M : Type w} [L.Structure M] [Nonempty M]
    {T : L.Theory} (hMT : M ⊨ T) {n : ℕ} {φ : L.BoundedFormula Empty n}
    (h : T.Provable φ) (xs : Fin n → M) : φ.Realize Empty.elim xs := by
  induction h with
  | ax hmem =>
    have h1 : (Empty.elim : Empty → M) = default := Subsingleton.elim _ _
    have h2 : xs = default := Subsingleton.elim _ _
    rw [h1, h2]
    exact (Theory.model_iff T).1 hMT _ hmem
  | propK _ _ => simp only [BoundedFormula.realize_imp]; exact fun h _ ↦ h
  | propS _ _ _ => simp only [BoundedFormula.realize_imp]; tauto
  | propDNE _ => simp
  | allInst _ _ =>
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all,
      BoundedFormula.realize_substLast]
    exact fun hall ↦ hall _
  | allDist _ _ =>
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all]
    exact fun h₁ h₂ a ↦ h₁ a (h₂ a)
  | allVac _ =>
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all,
      BoundedFormula.realize_liftAt_one_self]
    intro hφ a
    have hcomp : Fin.snoc xs a ∘ Fin.castSucc = xs := funext fun _ ↦ by simp
    rwa [hcomp]
  | allNonempty _ =>
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all,
      BoundedFormula.realize_liftAt_one_self]
    intro hall; obtain ⟨a⟩ := (inferInstance : Nonempty M)
    have hcomp : Fin.snoc xs a ∘ Fin.castSucc = xs := funext fun _ ↦ by simp
    simpa [hcomp] using hall a
  | eqRefl _ => simp
  | eqSymm _ _ => simp [eq_comm]
  | eqTrans _ _ _ =>
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual]
    exact Eq.trans
  | funcCong _ ts₁ ts₂ =>
    rw [BoundedFormula.realize_foldr_imp]; intro heq
    simp only [BoundedFormula.realize_bdEqual, Term.realize_func]; congr 1; ext i
    simpa only [BoundedFormula.realize_bdEqual] using
      heq ((ts₁ i).bdEqual (ts₂ i)) (List.mem_ofFn.2 ⟨i, rfl⟩)
  | relCong _ ts₁ ts₂ =>
    rw [BoundedFormula.realize_foldr_imp]; intro heq; simp only [BoundedFormula.Realize]
    have hts : (fun i ↦ (ts₁ i).realize (Sum.elim Empty.elim xs)) =
        (fun i ↦ (ts₂ i).realize (Sum.elim Empty.elim xs)) := funext fun i ↦ by
      simpa only [BoundedFormula.realize_bdEqual] using
        heq ((ts₁ i).bdEqual (ts₂ i)) (List.mem_ofFn.2 ⟨i, rfl⟩)
    simp only [hts]; exact id
  | mp _ _ ih₁ ih₂ => exact (BoundedFormula.realize_imp.1 (ih₁ xs)) (ih₂ xs)
  | gen _ ih => simp only [BoundedFormula.realize_all]; exact fun a ↦ ih (Fin.snoc xs a)
  | weaken _ ih => rw [BoundedFormula.realize_liftAt_one_self]; exact ih (xs ∘ Fin.castSucc)

private lemma model_of_theoryEntails {M : Type w} [L.Structure M] [Nonempty M]
    {T U : L.Theory} (hTU : TheoryEntails T U) (hMT : M ⊨ T) : M ⊨ U :=
  (Theory.model_iff U).2 fun ψ hψ ↦ by
    have h1 : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
    change BoundedFormula.Realize ψ default default
    rw [h1]
    exact realize_of_provable hMT (theoryEntails_iff.1 hTU ψ hψ) default

private abbrev trivialStructure (L : Language.{u, v}) (M : Type w) [Inhabited M] :
    L.Structure M where
  funMap _ _ := default
  RelMap _ _ := False

private lemma theoryEntails_cardGe_iff {m n : ℕ} (hm : 1 ≤ m) :
    TheoryEntails ({Sentence.cardGe L m} : L.Theory) {Sentence.cardGe L n} ↔ n ≤ m := by
  constructor
  · intro h; by_contra hlt; push Not at hlt
    have : Inhabited (ULift.{max u v} (Fin m)) := ⟨ULift.up ⟨0, hm⟩⟩
    let _ : L.Structure (ULift.{max u v} (Fin m)) := trivialStructure L _
    have hM : (ULift.{max u v} (Fin m)) ⊨ ({Sentence.cardGe L m} : L.Theory) :=
      (Theory.model_iff _).2 fun _ hψ ↦ by
        rw [Set.mem_singleton_iff.1 hψ, Sentence.realize_cardGe]; simp
    have hMn : (ULift.{max u v} (Fin m)) ⊨ Sentence.cardGe L n :=
      ((Theory.model_iff _).1 (model_of_theoryEntails h hM)) _ (Set.mem_singleton _)
    rw [Sentence.realize_cardGe] at hMn
    simp only [Cardinal.mk_fintype, Fintype.card_ulift, Fintype.card_fin, Nat.cast_le] at hMn
    omega
  · intro hnm; rw [theoryEntails_iff_models]; intro _ hψ
    rw [Set.mem_singleton_iff.1 hψ, Theory.models_sentence_iff]; intro M
    have hMm : (M : Type (max u v)) ⊨ Sentence.cardGe L m :=
      M.is_model.realize_of_mem _ (Set.mem_singleton _)
    rw [Sentence.realize_cardGe] at hMm ⊢
    exact le_trans (Nat.cast_le.2 hnm) hMm

private lemma not_isInconsistent_cardGe (L : Language.{u, v}) (n : ℕ) :
    ¬ IsInconsistent ({Sentence.cardGe L n} : L.Theory) := by
  intro hinc
  let _ : L.Structure (ULift.{max u v} (Fin (n + 1))) := trivialStructure L _
  have hM : (ULift.{max u v} (Fin (n + 1))) ⊨ ({Sentence.cardGe L n} : L.Theory) :=
    (Theory.model_iff _).2 fun _ hψ ↦ by
      rw [Set.mem_singleton_iff.1 hψ, Sentence.realize_cardGe]
      simp only [Cardinal.mk_fintype, Fintype.card_ulift, Fintype.card_fin, Nat.cast_le]
      omega
  exact ((Theory.model_iff _).1 (model_of_theoryEntails (isInconsistent_def _ ▸ hinc) hM)) ⊥
    (Set.mem_singleton _)

private lemma not_isTautological_cardGe (L : Language.{u, v}) {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsTautological ({Sentence.cardGe L n} : L.Theory) := by
  intro htaut
  let _ : L.Structure (ULift.{max u v} (Fin 1)) := trivialStructure L _
  have hM : (ULift.{max u v} (Fin 1)) ⊨ ({⊤} : L.Theory) :=
    (Theory.model_iff _).2 fun _ hψ ↦ by rw [Set.mem_singleton_iff.1 hψ]; simp
  have hnM : (ULift.{max u v} (Fin 1)) ⊨ Sentence.cardGe L n :=
    ((Theory.model_iff _).1 (model_of_theoryEntails (isTautological_iff.1 htaut) hM)) _
      (Set.mem_singleton _)
  rw [Sentence.realize_cardGe] at hnM
  simp only [Cardinal.mk_fintype, Fintype.card_ulift, Fintype.card_fin, Nat.cast_le] at hnM
  omega

/-- Iterated tautologies `⊤`, `⊤ ⟹ ⊤`, `⊤ ⟹ (⊤ ⟹ ⊤)`, … in any first-order language `L`. -/
def iterTop (L : Language.{u, v}) : ℕ → L.Sentence
  | 0 => ⊤
  | k + 1 => (⊤ : L.Sentence) ⟹ iterTop L k

lemma iterTop_zero (L : Language.{u, v}) : iterTop L 0 = (⊤ : L.Sentence) := by rfl

lemma iterTop_succ (L : Language.{u, v}) (k : ℕ) :
    iterTop L (k + 1) = ((⊤ : L.Sentence) ⟹ iterTop L k) := by rfl

private def impRightDepth {n : ℕ} : L.BoundedFormula Empty n → ℕ
  | .imp _ ψ => impRightDepth ψ + 1
  | _ => 0

private lemma impRightDepth_iterTop (k : ℕ) : impRightDepth (iterTop L k) = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterTop_succ]; change impRightDepth (iterTop L k) + 1 = k + 1 + 1; rw [ih]

/-- The iterated tautologies `iterTop L k` are pairwise distinct. -/
theorem iterTop_injective (L : Language.{u, v}) : Function.Injective (iterTop L) := by
  intro j k h
  have hd := congrArg impRightDepth h
  rw [impRightDepth_iterTop, impRightDepth_iterTop] at hd
  omega

/-- Every iterated tautology is provable in every theory `T`. -/
theorem provable_iterTop (T : L.Theory) (k : ℕ) : T.Provable (iterTop L k) := by
  induction k with
  | zero => exact Theory.provable_top T
  | succ k ih => rw [iterTop_succ]; exact .mp (.propK (iterTop L k) (⊤ : L.Sentence)) ih

/-- Every first-order language has infinitely many tautologies (sentences provable from `∅`). -/
theorem exists_infinitely_many_tautologies (L : Language.{u, v}) :
    {φ : L.Sentence | (∅ : L.Theory).Provable φ}.Infinite := by
  refine (Set.infinite_range_of_injective (iterTop_injective L)).mono ?_
  rintro _ ⟨k, rfl⟩
  exact provable_iterTop (∅ : L.Theory) k

/-- Iterated contradictions `∼ (iterTop L k)` in any first-order language `L`. -/
def iterBot (L : Language.{u, v}) (k : ℕ) : L.Sentence := ∼ (iterTop L k)

lemma iterBot_def (L : Language.{u, v}) (k : ℕ) : iterBot L k = ∼ (iterTop L k) := by rfl

/-- The iterated contradictions `iterBot L k` are pairwise distinct. -/
theorem iterBot_injective (L : Language.{u, v}) : Function.Injective (iterBot L) := by
  intro j k h
  have h' : (iterTop L j).imp .falsum = (iterTop L k).imp .falsum := h
  exact iterTop_injective L (BoundedFormula.imp.inj h').1

/-- Every iterated contradiction `{iterBot L k}` proves `⊥`. -/
theorem provable_bot_singleton_iterBot (L : Language.{u, v}) (k : ℕ) :
    ({iterBot L k} : L.Theory).Provable (⊥ : L.Sentence) :=
  .mp (.ax (Set.mem_singleton _)) (provable_iterTop ({iterBot L k} : L.Theory) k)

/-- Every first-order language has infinitely many contradictions. -/
theorem exists_infinitely_many_contradictions (L : Language.{u, v}) :
    {φ : L.Sentence | ({φ} : L.Theory).Provable (⊥ : L.Sentence)}.Infinite := by
  refine (Set.infinite_range_of_injective (iterBot_injective L)).mono ?_
  rintro _ ⟨k, rfl⟩
  exact provable_bot_singleton_iterBot L k

end AuxModels

/-! ### §1: Failure of Kolmogorov Complexity and `δ`-Complexity (`prop:nohp`) -/

section FailureOfComplexity

universe u v

variable {L : Language.{u, v}}

/-- Abstract failure of Kolmogorov-style complexity to satisfy `HP` (`prop:nohp`, Fallis 1996):
if `K : L.Sentence → ℕ` has finite sublevel sets, then no weighing extending `K` on singletons
can satisfy `HP` even at a single fixed theory `T`. -/
theorem not_satisfiesHP_of_finite_sublevel_at (T : L.Theory)
    {K : L.Sentence → ℕ} (hfin : ∀ c : ℕ, {φ : L.Sentence | K φ ≤ c}.Finite)
    {W : L.Theory → ℝ} (hW : ∀ φ : L.Sentence, W ({φ} : L.Theory) = (K φ : ℝ)) :
    ¬ (∀ ψ : L.Sentence, W ({ψ} : L.Theory) > W T → ¬ T.Provable ψ) := by
  intro hHP
  let c : ℕ := Nat.floor (max (W T) 0)
  have hinf : {φ : L.Sentence | T.Provable φ}.Infinite :=
    (exists_infinitely_many_tautologies L).mono fun _ hφ ↦
      Theory.Provable.mono (Set.empty_subset T) hφ
  obtain ⟨ψ, hψT, hψc⟩ := (hinf.sdiff (hfin c)).nonempty
  have hgt_nat : c < K ψ := by change ¬ K ψ ≤ c at hψc; omega
  have hW_lt : W T < W ({ψ} : L.Theory) := by
    rw [hW ψ]
    have h1 : W T ≤ max (W T) 0 := le_max_left _ _
    have h2 : max (W T) 0 < (c : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (c : ℝ) + 1 ≤ (K ψ : ℝ) := by exact_mod_cast hgt_nat
    linarith
  exact hHP ψ hW_lt hψT

/-- No weighing extending a complexity function with finite sublevel sets satisfies `HP`
(`prop:nohp`). -/
theorem not_satisfiesHP_of_finite_sublevel
    {K : L.Sentence → ℕ} (hfin : ∀ c : ℕ, {φ : L.Sentence | K φ ≤ c}.Finite)
    {W : L.Theory → ℝ} (hW : ∀ φ : L.Sentence, W ({φ} : L.Theory) = (K φ : ℝ)) :
    ¬ SatisfiesHP W := fun hHP ↦
  not_satisfiesHP_of_finite_sublevel_at (∅ : L.Theory) hfin hW fun _ hgt ↦ hHP.sentence hgt

/-- Concrete `prop:nohp` for plain Kolmogorov complexity `Computability.plainComplexity` under any
injective binary encoding of sentences. -/
theorem not_satisfiesHP_plainComplexity {enc : L.Sentence → List Bool}
    (henc : Function.Injective enc) {W : L.Theory → ℝ}
    (hW : ∀ φ : L.Sentence, W ({φ} : L.Theory) = (plainComplexity (enc φ) : ℝ)) :
    ¬ SatisfiesHP W :=
  not_satisfiesHP_of_finite_sublevel (K := fun φ ↦ plainComplexity (enc φ))
    (fun c ↦ ((finite_plainComplexity_lt (c + 1)).preimage henc.injOn).subset
      fun _ hφ ↦ Nat.lt_succ_of_le hφ) hW

/-- Concrete `prop:nohp` for prefix-free Kolmogorov complexity `Computability.prefixComplexity`
under any injective binary encoding of sentences. -/
theorem not_satisfiesHP_prefixComplexity {enc : L.Sentence → List Bool}
    (henc : Function.Injective enc) {W : L.Theory → ℝ}
    (hW : ∀ φ : L.Sentence, W ({φ} : L.Theory) = (prefixComplexity (enc φ) : ℝ)) :
    ¬ SatisfiesHP W :=
  not_satisfiesHP_of_finite_sublevel (K := fun φ ↦ prefixComplexity (enc φ))
    (fun c ↦ (finite_prefixComplexity_le c).preimage henc.injOn) hW

private lemma not_satisfiesHP_delta_of_taut {op : L.Sentence → L.Sentence}
    (htaut : ∀ φ : L.Sentence, (∅ : L.Theory).Provable (op φ))
    {K len : L.Sentence → ℕ} {m n : ℕ}
    (hlen : ∀ φ : L.Sentence, len (op φ) = len φ + m)
    (hK : ∀ φ : L.Sentence, K φ ≤ K (op φ) + n)
    (hunb : ∀ B : ℤ, ∃ φ : L.Sentence, B < (K φ : ℤ) - (len φ : ℤ))
    {W : L.Theory → ℝ}
    (hW : ∀ φ : L.Sentence, W ({φ} : L.Theory) = ((K φ : ℤ) - (len φ : ℤ) : ℝ)) :
    ¬ SatisfiesHP W := by
  intro hHP
  let T : L.Theory := ∅
  obtain ⟨φ, hφ⟩ := hunb (Int.ceil (W T) + (m : ℤ) + (n : ℤ))
  have hW_gt : W ({op φ} : L.Theory) > W T := by
    rw [hW (op φ), hlen φ]
    have hK' : (K φ : ℤ) ≤ (K (op φ) : ℤ) + (n : ℤ) := by exact_mod_cast hK φ
    have hceil : W T ≤ (Int.ceil (W T) : ℝ) := Int.le_ceil (W T)
    have hdiff : (Int.ceil (W T) : ℤ) < (K (op φ) : ℤ) - ((len φ + m : ℕ) : ℤ) := by
      push_cast; omega
    have hdiff_r : (Int.ceil (W T) : ℝ) <
        ((K (op φ) : ℤ) - ((len φ + m : ℕ) : ℤ) : ℝ) := by exact_mod_cast hdiff
    linarith
  exact hHP.sentence hW_gt (htaut φ)

/-- Abstract failure of Calude–Jürgensen's `δ`-complexity via the tautology `⊥ ⟹ φ`
(`prop:nohp`, L237–250). -/
theorem not_satisfiesHP_delta_botImp {K len : L.Sentence → ℕ} {m n : ℕ}
    (hlen : ∀ φ : L.Sentence, len (⊥ ⟹ φ) = len φ + m)
    (hK : ∀ φ : L.Sentence, K φ ≤ K (⊥ ⟹ φ) + n)
    (hunb : ∀ B : ℤ, ∃ φ : L.Sentence, B < (K φ : ℤ) - (len φ : ℤ))
    {W : L.Theory → ℝ}
    (hW : ∀ φ : L.Sentence, W ({φ} : L.Theory) = ((K φ : ℤ) - (len φ : ℤ) : ℝ)) :
    ¬ SatisfiesHP W :=
  not_satisfiesHP_delta_of_taut (op := fun φ ↦ ⊥ ⟹ φ) (fun φ ↦ Theory.Provable.efq φ)
    hlen hK hunb hW

/-- Abstract failure of Calude–Jürgensen's `δ`-complexity via the tautology `φ ⟹ ⊤`
(`prop:nohp`, L250). -/
theorem not_satisfiesHP_delta_impTop {K len : L.Sentence → ℕ} {m n : ℕ}
    (hlen : ∀ φ : L.Sentence, len (φ ⟹ ⊤) = len φ + m)
    (hK : ∀ φ : L.Sentence, K φ ≤ K (φ ⟹ ⊤) + n)
    (hunb : ∀ B : ℤ, ∃ φ : L.Sentence, B < (K φ : ℤ) - (len φ : ℤ))
    {W : L.Theory → ℝ}
    (hW : ∀ φ : L.Sentence, W ({φ} : L.Theory) = ((K φ : ℤ) - (len φ : ℤ) : ℝ)) :
    ¬ SatisfiesHP W :=
  not_satisfiesHP_delta_of_taut (op := fun φ ↦ φ ⟹ ⊤)
    (fun φ ↦ .mp (.propK (⊤ : L.Sentence) φ) (Theory.provable_top _)) hlen hK hunb hW

/-- Unboundedness of `δ(x) = prefixComplexity x - x.length` on binary strings `List Bool`,
proved from Kraft's inequality `tsum_real_two_inv_pow_prefixComplexity_le_one`. -/
theorem unbounded_prefixComplexity_sub_length :
    ∀ B : ℤ, ∃ x : List Bool, B < (prefixComplexity x : ℤ) - (x.length : ℤ) := by
  intro B; by_contra hall; push Not at hall
  let M : ℕ := B.toNat
  have hle : ∀ x : List Bool, prefixComplexity x ≤ x.length + M := fun x ↦ by
    have hx := hall x; omega
  let N : ℕ := 2 ^ M + 1
  let S : ℕ → Finset (List Bool) := fun k ↦
    (Finset.univ : Finset (Fin k → Bool)).image List.ofFn
  have hlenS : ∀ k : ℕ, ∀ x ∈ S k, x.length = k := fun k x hx ↦ by
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.1 hx; exact List.length_ofFn
  have hcardS : ∀ k : ℕ, (S k).card = 2 ^ k := fun k ↦ by
    rw [Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) S := fun j _ k _ hjk ↦ by
    simp only [Function.onFun, Finset.disjoint_left]
    exact fun x hxj hxk ↦ hjk ((hlenS j x hxj).symm.trans (hlenS k x hxk))
  have h2pow : ∀ k : ℕ, (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := fun k ↦ by rw [← mul_pow]; norm_num
  have hsum_k : ∀ k : ℕ, (2 : ℝ)⁻¹ ^ M ≤ ∑ x ∈ S k, (2 : ℝ)⁻¹ ^ prefixComplexity x := fun k ↦ by
    calc
      (2 : ℝ)⁻¹ ^ M = ((S k).card : ℝ) * (2 : ℝ)⁻¹ ^ (k + M) := by
        rw [hcardS k, pow_add, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, h2pow k, one_mul]
      _ = ∑ _x ∈ S k, (2 : ℝ)⁻¹ ^ (k + M) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S k, (2 : ℝ)⁻¹ ^ prefixComplexity x := Finset.sum_le_sum fun x hx ↦
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by simpa [hlenS k x hx] using hle x)
  have hsum_big :
      1 < ∑ x ∈ (Finset.range N).biUnion S, (2 : ℝ)⁻¹ ^ prefixComplexity x := by
    rw [Finset.sum_biUnion hdisj]
    calc
      (1 : ℝ) < (N : ℝ) * (2 : ℝ)⁻¹ ^ M := by
        have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ M := by positivity
        have hN : (N : ℝ) * (2 : ℝ)⁻¹ ^ M = 1 + (2 : ℝ)⁻¹ ^ M := by
          simp only [N, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, add_mul,
            h2pow M, one_mul]
        linarith
      _ = ∑ _k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ M := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N, ∑ x ∈ S k, (2 : ℝ)⁻¹ ^ prefixComplexity x :=
        Finset.sum_le_sum fun k _ ↦ hsum_k k
  have hsum_le :
      ∑ x ∈ (Finset.range N).biUnion S, (2 : ℝ)⁻¹ ^ prefixComplexity x ≤ 1 :=
    (summable_two_inv_pow_prefixComplexity.sum_le_tsum _ fun _ _ ↦ by positivity).trans
      tsum_real_two_inv_pow_prefixComplexity_le_one
  linarith

private def bitSentence : List Bool → Language.empty.Sentence
  | [] => BoundedFormula.all .falsum
  | false :: xs => (⊤ : Language.empty.Sentence) ⟹ bitSentence xs
  | true :: xs => (∼ (⊤ : Language.empty.Sentence)) ⟹ bitSentence xs

private def bitTag : ∀ {n : ℕ}, Language.empty.BoundedFormula Empty n → Option Bool
  | _, .imp .falsum .falsum => some false
  | _, .imp (.imp .falsum .falsum) .falsum => some true
  | _, _ => none

private lemma eq_of_bitTag_eq_some {φ : Language.empty.Sentence} {b : Bool}
    (h : bitTag φ = some b) :
    φ = if b then ∼ (⊤ : Language.empty.Sentence) else (⊤ : Language.empty.Sentence) := by
  cases φ with
  | imp a c =>
    cases a with
    | falsum => cases c <;> simp only [bitTag, Option.some.injEq, reduceCtorEq] at h; subst h; rfl
    | imp a₁ a₂ =>
      cases a₁ with
      | falsum =>
        cases a₂ with
        | falsum =>
          cases c <;> simp only [bitTag, Option.some.injEq, reduceCtorEq] at h; subst h; rfl
        | _ => simp [bitTag] at h
      | _ => simp [bitTag] at h
    | _ => simp [bitTag] at h
  | _ => simp [bitTag] at h

private def bitDecode : ∀ {n : ℕ}, Language.empty.BoundedFormula Empty n → Option (List Bool)
  | _, .all .falsum => some []
  | _, .imp lhs φ => (bitTag lhs).bind fun b ↦ (bitDecode φ).map (b :: ·)
  | _, _ => none

private lemma bitDecode_bitSentence (x : List Bool) : bitDecode (bitSentence x) = some x := by
  induction x with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [bitSentence, bitDecode, bitTag, ih]

private lemma eq_bitSentence_of_bitDecode_eq_some {φ : Language.empty.Sentence} {x : List Bool} :
    bitDecode φ = some x → φ = bitSentence x := by
  induction x generalizing φ with
  | nil =>
    cases φ with
    | all ψ => cases ψ with | falsum => intro _; rfl | _ => intro h; simp [bitDecode] at h
    | imp _ _ =>
      intro h; simp only [bitDecode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, _, _, _, hnil⟩ := h; cases hnil
    | _ => intro h; simp [bitDecode] at h
  | cons b xs ih =>
    cases φ with
    | imp lhs ψ =>
      intro h; simp only [bitDecode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨b', hb', xs', hxs', hcons⟩ := h
      obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
      rw [eq_of_bitTag_eq_some hb', ih hxs']; cases b' <;> rfl
    | all ψ => cases ψ <;> (intro h; simp [bitDecode] at h)
    | _ => intro h; simp [bitDecode] at h

private def rawTerm {n : ℕ} : Language.empty.Term (Empty ⊕ Fin n) → ℕ
  | .var (.inl e) => e.elim
  | .var (.inr i) => i.val
  | .func f _ => f.elim

private lemma rawTerm_injective {n : ℕ} : Function.Injective (rawTerm (n := n)) := by
  rintro (⟨e | i₁⟩ | f) (⟨e | i₂⟩ | f) h
  · exact e.elim
  · exact e.elim
  · exact f.elim
  · exact e.elim
  · exact congrArg (fun i ↦ Term.var (Sum.inr i)) (Fin.ext h)
  · exact f.elim
  · exact f.elim
  · exact f.elim
  · exact f.elim

private def rawFormula : ∀ {n : ℕ}, Language.empty.BoundedFormula Empty n → ℕ
  | _, .falsum => 0
  | _, .equal t₁ t₂ => 4 * Nat.pair (rawTerm t₁) (rawTerm t₂) + 1
  | _, .rel R _ => R.elim
  | _, .imp φ₁ φ₂ => 4 * Nat.pair (rawFormula φ₁) (rawFormula φ₂) + 2
  | _, .all φ => 4 * rawFormula φ + 3

private lemma rawFormula_injective :
    ∀ {n : ℕ}, Function.Injective (rawFormula (n := n)) := by
  intro n φ₁ φ₂ h
  induction φ₁ with
  | falsum =>
    cases φ₂ with
    | falsum => rfl
    | rel R _ => exact R.elim
    | _ => simp only [rawFormula] at h; omega
  | equal t₁ t₂ =>
    cases φ₂ with
    | equal s₁ s₂ =>
      simp only [rawFormula] at h
      have hp : Nat.pair (rawTerm t₁) (rawTerm t₂) = Nat.pair (rawTerm s₁) (rawTerm s₂) := by omega
      obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 hp
      rw [rawTerm_injective h₁, rawTerm_injective h₂]
    | rel R _ => exact R.elim
    | _ => simp only [rawFormula] at h; omega
  | rel R _ => exact R.elim
  | imp φ₁ ψ₁ ih₁ ih₂ =>
    cases φ₂ with
    | imp φ₂ ψ₂ =>
      simp only [rawFormula] at h
      have hp : Nat.pair (rawFormula φ₁) (rawFormula ψ₁) =
          Nat.pair (rawFormula φ₂) (rawFormula ψ₂) := by omega
      obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 hp
      rw [ih₁ h₁, ih₂ h₂]
    | rel R _ => exact R.elim
    | _ => simp only [rawFormula] at h; omega
  | all φ₁ ih =>
    cases φ₂ with
    | all φ₂ => simp only [rawFormula] at h; congr 1; exact ih (by omega)
    | rel R _ => exact R.elim
    | _ => simp only [rawFormula] at h; omega

private def nonBotImpEncode (φ : Language.empty.Sentence) : List Bool :=
  match bitDecode φ with
  | some x => false :: x
  | none => true :: true :: List.replicate (rawFormula φ) true

private lemma nonBotImpEncode_injective : Function.Injective nonBotImpEncode := by
  intro φ₁ φ₂ h; simp only [nonBotImpEncode] at h
  split at h
  · rename_i x₁ hx₁; split at h
    · rename_i x₂ hx₂; simp only [List.cons.injEq, true_and] at h
      rw [eq_bitSentence_of_bitDecode_eq_some hx₁, eq_bitSentence_of_bitDecode_eq_some hx₂, h]
    · simp at h
  · split at h
    · simp at h
    · simp only [List.cons.injEq, true_and] at h
      have hlen := congrArg List.length h; simp only [List.length_replicate] at hlen
      exact rawFormula_injective hlen

private lemma nonBotImpEncode_ne_true_false (φ : Language.empty.Sentence) (t : List Bool) :
    nonBotImpEncode φ ≠ true :: false :: t := by
  simp only [nonBotImpEncode]; split <;> simp

private def stripBotImp :
    ∀ {n : ℕ}, Language.empty.BoundedFormula Empty n → ℕ × Language.empty.BoundedFormula Empty n
  | _, .imp .falsum φ => let p := stripBotImp φ; (p.1 + 1, p.2)
  | _, φ => (0, φ)

private def addBotImp :
    ℕ → ∀ {n : ℕ}, Language.empty.BoundedFormula Empty n → Language.empty.BoundedFormula Empty n
  | 0, _, φ => φ
  | k + 1, _, φ => .imp .falsum (addBotImp k φ)

private lemma addBotImp_stripBotImp :
    ∀ {n : ℕ} (φ : Language.empty.BoundedFormula Empty n),
      addBotImp (stripBotImp φ).1 (stripBotImp φ).2 = φ
  | _, .imp .falsum φ => by
    simp only [stripBotImp, addBotImp]
    exact congrArg (BoundedFormula.imp .falsum) (addBotImp_stripBotImp φ)
  | _, .falsum | _, .equal _ _ | _, .all _ | _, .imp (.equal _ _) _
  | _, .imp (.imp _ _) _ | _, .imp (.all _) _ => rfl
  | _, .rel R _ | _, .imp (.rel R _) _ => R.elim

/-- Concrete injective binary encoding of `Language.empty.Sentence` satisfying
`emptySentenceEncode (⊥ ⟹ φ) = [true, false] ++ emptySentenceEncode φ` and realizing
`[false] ++ x` for every binary string `x : List Bool`. -/
def emptySentenceEncode (φ : Language.empty.Sentence) : List Bool :=
  (List.replicate (stripBotImp φ).1 [true, false]).flatten ++ nonBotImpEncode (stripBotImp φ).2

lemma emptySentenceEncode_bot_imp (φ : Language.empty.Sentence) :
    emptySentenceEncode (⊥ ⟹ φ) = [true, false] ++ emptySentenceEncode φ := by rfl

private lemma emptySentenceEncode_bitSentence (x : List Bool) :
    emptySentenceEncode (bitSentence x) = false :: x := by
  cases x with
  | nil => rw [emptySentenceEncode]; simp [bitSentence, stripBotImp, nonBotImpEncode, bitDecode]
  | cons b xs =>
    cases b <;>
      · rw [emptySentenceEncode]
        simp [bitSentence, stripBotImp, nonBotImpEncode, bitDecode, bitTag, bitDecode_bitSentence]

/-- `emptySentenceEncode` is injective on all sentences of `Language.empty`. -/
theorem emptySentenceEncode_injective : Function.Injective emptySentenceEncode := by
  have hrep : ∀ (k₁ k₂ : ℕ) (ψ₁ ψ₂ : Language.empty.Sentence),
      (List.replicate k₁ [true, false]).flatten ++ nonBotImpEncode ψ₁ =
      (List.replicate k₂ [true, false]).flatten ++ nonBotImpEncode ψ₂ →
      k₁ = k₂ ∧ ψ₁ = ψ₂ := by
    intro k₁; induction k₁ with
    | zero =>
      intro k₂ ψ₁ ψ₂ h; cases k₂ with
      | zero => exact ⟨rfl, nonBotImpEncode_injective h⟩
      | succ _ => exact absurd h (nonBotImpEncode_ne_true_false ψ₁ _)
    | succ k₁ ih =>
      intro k₂ ψ₁ ψ₂ h; cases k₂ with
      | zero => exact absurd h.symm (nonBotImpEncode_ne_true_false ψ₂ _)
      | succ k₂ =>
        simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append,
          List.cons.injEq, true_and] at h
        obtain ⟨hk, hψ⟩ := ih k₂ ψ₁ ψ₂ h
        exact ⟨congrArg Nat.succ hk, hψ⟩
  intro φ₁ φ₂ h
  obtain ⟨hk, hψ⟩ := hrep _ _ _ _ h
  rw [← addBotImp_stripBotImp φ₁, ← addBotImp_stripBotImp φ₂, hk, hψ]

/-- Concrete instantiation of `prop:nohp` for Calude–Jürgensen's `δ`-complexity based on
`Computability.prefixComplexity` and `emptySentenceEncode`. -/
theorem not_satisfiesHP_delta_prefixComplexity {W : Language.empty.Theory → ℝ}
    (hW : ∀ φ : Language.empty.Sentence,
      W ({φ} : Language.empty.Theory) =
        ((prefixComplexity (emptySentenceEncode φ) : ℤ) -
          ((emptySentenceEncode φ).length : ℤ) : ℝ)) :
    ¬ SatisfiesHP W := by
  have hcomp_drop2 : Computable (fun x : List Bool ↦ x.drop 2) := by
    have heq : (fun x : List Bool ↦ x.drop 2) = fun x : List Bool ↦ x.tail.tail := by
      funext x; cases x with | nil => rfl | cons _ xs => cases xs <;> rfl
    rw [heq]; exact (Primrec.list_tail.comp Primrec.list_tail).to_comp
  obtain ⟨n, hn⟩ := exists_complexity_map_le hcomp_drop2
  obtain ⟨c, hc⟩ := exists_complexity_map_le (Primrec.list_tail (α := Bool)).to_comp
  refine not_satisfiesHP_delta_botImp
    (K := fun φ ↦ prefixComplexity (emptySentenceEncode φ))
    (len := fun φ ↦ (emptySentenceEncode φ).length) (m := 2) (n := n)
    (fun φ ↦ by rw [emptySentenceEncode_bot_imp, List.length_append]; simp [add_comm])
    (fun φ ↦ by
      have hdrop : (emptySentenceEncode (⊥ ⟹ φ)).drop 2 = emptySentenceEncode φ := by
        simp [emptySentenceEncode_bot_imp]
      simpa [hdrop] using (hn (emptySentenceEncode (⊥ ⟹ φ)) []).2.2.2)
    (fun B ↦ ?_) hW
  obtain ⟨x, hx⟩ := unbounded_prefixComplexity_sub_length (B + (c : ℤ) + 1)
  refine ⟨bitSentence x, ?_⟩
  rw [emptySentenceEncode_bitSentence]
  have htail : prefixComplexity x ≤ prefixComplexity (false :: x) + c := by
    simpa using (hc (false :: x) []).2.2.2
  have hlen : (false :: x).length = x.length + 1 := rfl
  rw [hlen]; omega

end FailureOfComplexity

/-! ### §2 & §2.2: Finitely-Many-Valued Weightings (`thm:m`, `thm:wv`, `prop:3,5`) -/

section FinitelyManyWeights

universe u v w

variable {Φ : Type*} {L : Language.{u, v}}

/-- Every constant weighing on first-order theories satisfies `HP` (§2, L274). -/
theorem constWeight_satisfiesHP (c : ℝ) : SatisfiesHP (fun _ : L.Theory ↦ c) :=
  satisfiesHP_iff_le.2 fun _ _ _ ↦ le_rfl

/-- Every constant weighing on propositional theories satisfies `HP` (§2, L274). -/
theorem propConstWeight_satisfiesHP (c : ℝ) : PropSatisfiesHP (fun _ : PropTheory Φ ↦ c) :=
  propSatisfiesHP_iff_le.2 fun _ _ _ ↦ le_rfl

/-- For every propositional valuation `v`, `weightEval v` satisfies `HP` (`thm:m`). -/
theorem weightEval_satisfiesHP (v : Φ → Bool) : PropSatisfiesHP (weightEval v) := by
  rw [propSatisfiesHP_iff_le]; intro T U hTU
  by_cases hT : PropModels v T
  · rw [weightEval_eq_zero_of_models hT, weightEval_eq_zero_of_models (propEntails_iff.1 hTU v hT)]
  · rw [weightEval_eq_one_of_not_models hT]
    by_cases hU : PropModels v U
    · rw [weightEval_eq_zero_of_models hU]; norm_num
    · rw [weightEval_eq_one_of_not_models hU]

/-- For every nonempty first-order structure `M`, `weightModel M` satisfies `HP` (`thm:m`). -/
theorem weightModel_satisfiesHP (M : Type w) [L.Structure M] [Nonempty M] :
    SatisfiesHP (weightModel (L := L) M) := by
  rw [satisfiesHP_iff_le]; intro T U hTU
  by_cases hT : M ⊨ T
  · rw [weightModel_eq_zero_iff.2 hT, weightModel_eq_zero_iff.2 (model_of_theoryEntails hTU hT)]
  · rw [weightModel_eq_one_iff.2 hT]
    by_cases hU : M ⊨ U
    · rw [weightModel_eq_zero_iff.2 hU]; norm_num
    · rw [weightModel_eq_one_iff.2 hU]

/-- If `V` is tautological, then `weightLower V = weightTop` (§2.2 (a), L441). -/
theorem weightLower_eq_weightTop_of_isTautological {V : L.Theory} (hV : IsTautological V) :
    weightLower V = weightTop := by
  funext T; by_cases hT : IsTautological T
  · rw [weightTop_eq_zero_iff.2 hT,
      weightLower_eq_zero_iff.2 (theoryEntails_of_isTautological V hT)]
  · rw [weightTop_eq_one_iff.2 hT, weightLower_eq_one_iff.2]
    exact fun hVT ↦ hT (isTautological_iff.2 (theoryEntails_trans (isTautological_iff.1 hV) hVT))

/-- If `V` is tautological, then `weightUpper V` is identically `1` (§2.2 (a), L441). -/
theorem weightUpper_eq_one_of_isTautological {V : L.Theory} (hV : IsTautological V) :
    weightUpper V = fun _ ↦ 1 :=
  funext fun T ↦ weightUpper_eq_one_iff.2 (theoryEntails_of_isTautological T hV)

/-- If `V` is inconsistent, then `weightLower V` is identically `0` (§2.2 (b), L443). -/
theorem weightLower_eq_zero_of_isInconsistent {V : L.Theory} (hV : IsInconsistent V) :
    weightLower V = fun _ ↦ 0 :=
  funext fun T ↦ weightLower_eq_zero_iff.2 (theoryEntails_of_isInconsistent hV T)

/-- If `V` is inconsistent, then `weightUpper V = weightBot` (§2.2 (b), L443). -/
theorem weightUpper_eq_weightBot_of_isInconsistent {V : L.Theory} (hV : IsInconsistent V) :
    weightUpper V = weightBot := by
  funext T; by_cases hT : IsInconsistent T
  · rw [weightBot_eq_one_iff.2 hT, weightUpper_eq_one_iff.2 (theoryEntails_of_isInconsistent hT V)]
  · rw [weightBot_eq_zero_iff.2 hT, weightUpper_eq_zero_iff.2]
    exact fun hTV ↦ hT (isInconsistent_def _ ▸ theoryEntails_trans hTV (isInconsistent_def _ ▸ hV))

/-- For every fixed theory `V`, `weightLower V` satisfies `HP` (`thm:wv`). -/
theorem weightLower_satisfiesHP (V : L.Theory) : SatisfiesHP (weightLower V) := by
  rw [satisfiesHP_iff_le]; intro T U hTU
  by_cases hVT : TheoryEntails V T
  · rw [weightLower_eq_zero_iff.2 hVT, weightLower_eq_zero_iff.2 (theoryEntails_trans hVT hTU)]
  · rw [weightLower_eq_one_iff.2 hVT]
    by_cases hVU : TheoryEntails V U
    · rw [weightLower_eq_zero_iff.2 hVU]; norm_num
    · rw [weightLower_eq_one_iff.2 hVU]

/-- For every fixed theory `V`, `weightUpper V` satisfies `HP` (`thm:wv`). -/
theorem weightUpper_satisfiesHP (V : L.Theory) : SatisfiesHP (weightUpper V) := by
  rw [satisfiesHP_iff_le]; intro T U hTU
  by_cases hUV : TheoryEntails U V
  · rw [weightUpper_eq_one_iff.2 hUV, weightUpper_eq_one_iff.2 (theoryEntails_trans hTU hUV)]
  · rw [weightUpper_eq_zero_iff.2 hUV]
    by_cases hTV : TheoryEntails T V
    · rw [weightUpper_eq_one_iff.2 hTV]; norm_num
    · rw [weightUpper_eq_zero_iff.2 hTV]

/-- The tautology weighing `weightTop` satisfies `HP` (corollary of `thm:wv`). -/
theorem weightTop_satisfiesHP : SatisfiesHP (weightTop (L := L)) := by
  have htop : IsTautological ({⊤} : L.Theory) := isTautological_iff.2 (theoryEntails_refl _)
  rw [← weightLower_eq_weightTop_of_isTautological htop]
  exact weightLower_satisfiesHP ({⊤} : L.Theory)

/-- The drastic inconsistency weighing `weightBot` satisfies `HP` (corollary of `thm:wv`). -/
theorem weightBot_satisfiesHP : SatisfiesHP (weightBot (L := L)) := by
  have hbot : IsInconsistent ({⊥} : L.Theory) := isInconsistent_def _ ▸ theoryEntails_refl _
  rw [← weightUpper_eq_weightBot_of_isInconsistent hbot]
  exact weightUpper_satisfiesHP ({⊥} : L.Theory)

private lemma isTautological_of_entails {T U : L.Theory}
    (hT : IsTautological T) (hTU : TheoryEntails T U) : IsTautological U :=
  isTautological_iff.2 (theoryEntails_trans (isTautological_iff.1 hT) hTU)

private lemma isInconsistent_of_entails {T U : L.Theory}
    (hTU : TheoryEntails T U) (hU : IsInconsistent U) : IsInconsistent T :=
  isInconsistent_def _ ▸ theoryEntails_trans hTU (isInconsistent_def _ ▸ hU)

/-- The three-valued weighing `weightThree` satisfies `HP` (`prop:3,5`). -/
theorem weightThree_satisfiesHP : SatisfiesHP (weightThree (L := L)) := by
  rw [satisfiesHP_iff_le]; intro T U hTU; classical
  rw [weightThree_def, weightThree_def]
  by_cases hU1 : IsTautological U
  · simp only [hU1, ite_true]; split_ifs <;> norm_num
  · by_cases hT1 : IsTautological T
    · exact absurd (isTautological_of_entails hT1 hTU) hU1
    · simp only [hU1, hT1, ite_false]
      by_cases hU2 : IsInconsistent U
      · simp only [hU2, isInconsistent_of_entails hTU hU2, ite_true, le_refl]
      · simp only [hU2, ite_false]; split_ifs <;> norm_num

/-- The four-valued weighing `weightFour V` satisfies `HP` for every theory `V` (`prop:3,5`). -/
theorem weightFour_satisfiesHP (V : L.Theory) : SatisfiesHP (weightFour V) := by
  rw [satisfiesHP_iff_le]; intro T U hTU; classical
  rw [weightFour_def, weightFour_def]
  by_cases hU1 : IsInconsistent U
  · simp only [hU1, isInconsistent_of_entails hTU hU1, ite_true, le_refl]
  · by_cases hT1 : IsInconsistent T
    · simp only [hU1, hT1, ite_false, ite_true]; split_ifs <;> norm_num
    · simp only [hU1, hT1, ite_false]
      by_cases hU2 : TheoryEntails U V ∧ ¬ TheoryEntails V U
      · have hT2 : TheoryEntails T V ∧ ¬ TheoryEntails V T :=
          ⟨theoryEntails_trans hTU hU2.1, fun h ↦ hU2.2 (theoryEntails_trans h hTU)⟩
        rw [ite_eq_left_iff.2 fun h ↦ absurd hU2 h, ite_eq_left_iff.2 fun h ↦ absurd hT2 h]
      · rw [ite_eq_right_iff.2 fun h ↦ absurd h hU2]
        by_cases hU3 : ¬ TheoryEntails U V ∧ TheoryEntails V U
        · rw [ite_eq_left_iff.2 fun h ↦ absurd hU3 h]; split_ifs <;> norm_num
        · rw [ite_eq_right_iff.2 fun h ↦ absurd h hU3]
          by_cases hT2 : TheoryEntails T V ∧ ¬ TheoryEntails V T
          · rw [ite_eq_left_iff.2 fun h ↦ absurd hT2 h]; norm_num
          · rw [ite_eq_right_iff.2 fun h ↦ absurd h hT2]
            by_cases hT3 : ¬ TheoryEntails T V ∧ TheoryEntails V T
            · exfalso
              have hVU : TheoryEntails V U := theoryEntails_trans hT3.2 hTU
              have hUV : TheoryEntails U V := by by_contra h; exact hU3 ⟨h, hVU⟩
              exact hT3.1 (theoryEntails_trans hTU hUV)
            · rw [ite_eq_right_iff.2 fun h ↦ absurd h hT3]

/-- The five-valued weighing `weightFive V` satisfies `HP` for every theory `V` (`prop:3,5`). -/
theorem weightFive_satisfiesHP (V : L.Theory) : SatisfiesHP (weightFive V) := by
  rw [satisfiesHP_iff_le]; intro T U hTU; classical
  rw [weightFive_def, weightFive_def]
  by_cases hU0 : IsTautological U
  · simp only [hU0, ite_true]; split_ifs <;> norm_num
  · by_cases hT0 : IsTautological T
    · exact absurd (isTautological_of_entails hT0 hTU) hU0
    · simp only [hU0, hT0, ite_false]
      have h4 : weightFour V U ≤ weightFour V T :=
        satisfiesHP_iff_le.1 (weightFour_satisfiesHP V) T U hTU
      rw [weightFour_def, weightFour_def] at h4
      split_ifs at h4 ⊢ <;> linarith

/-- Exact-value witness showing `weightThree` attains all three values `0, 1, 2` over
`Language.empty` (`prop:3,5`). -/
theorem weightThree_attains_values :
    weightThree ({(⊤ : Language.empty.Sentence)} : Language.empty.Theory) = 0 ∧
    weightThree ({Sentence.cardGe Language.empty 2} : Language.empty.Theory) = 1 ∧
    weightThree ({(⊥ : Language.empty.Sentence)} : Language.empty.Theory) = 2 := by
  classical
  have htop : IsTautological ({(⊤ : Language.empty.Sentence)} : Language.empty.Theory) :=
    isTautological_iff.2 (theoryEntails_refl _)
  have hbot : IsInconsistent ({(⊥ : Language.empty.Sentence)} : Language.empty.Theory) :=
    isInconsistent_def _ ▸ theoryEntails_refl _
  have hnt : ¬ IsTautological ({(⊥ : Language.empty.Sentence)} : Language.empty.Theory) :=
    fun h ↦ not_isInconsistent_of_isTautological h hbot
  refine ⟨by rw [weightThree_def]; simp only [htop, ite_true], ?_,
    by rw [weightThree_def]; simp only [hnt, hbot, ite_false, ite_true]⟩
  rw [weightThree_def]
  simp only [not_isTautological_cardGe Language.empty (n := 2) (by omega),
    not_isInconsistent_cardGe Language.empty 2, ite_false]

/-- Exact-value witness showing `weightFour {cardGe 3}` attains all four values `0, 1, 2, 3` over
`Language.empty` (`prop:3,5`). -/
theorem weightFour_attains_values :
    let V : Language.empty.Theory := {Sentence.cardGe Language.empty 3}
    ¬ IsTautological V ∧ ¬ IsInconsistent V ∧
    weightFour V ({⊤} : Language.empty.Theory) = 0 ∧
    weightFour V V = 1 ∧
    weightFour V ({Sentence.cardGe Language.empty 4} : Language.empty.Theory) = 2 ∧
    weightFour V ({⊥} : Language.empty.Theory) = 3 := by
  classical
  set V : Language.empty.Theory := {Sentence.cardGe Language.empty 3}
  have hV₁ : ¬ IsTautological V := not_isTautological_cardGe Language.empty (by omega)
  have hV₂ : ¬ IsInconsistent V := not_isInconsistent_cardGe Language.empty 3
  have htop : IsTautological ({(⊤ : Language.empty.Sentence)} : Language.empty.Theory) :=
    isTautological_iff.2 (theoryEntails_refl _)
  have hbot : IsInconsistent ({(⊥ : Language.empty.Sentence)} : Language.empty.Theory) :=
    isInconsistent_def _ ▸ theoryEntails_refl _
  refine ⟨hV₁, hV₂, ?_, ?_, ?_, by rw [weightFour_def]; simp only [hbot, ite_true]⟩
  · rw [weightFour_def]
    have h1 := not_isInconsistent_of_isTautological htop
    have h2 : ¬ TheoryEntails ({(⊤ : Language.empty.Sentence)} : Language.empty.Theory) V :=
      fun h ↦ hV₁ (isTautological_iff.2 h)
    have h3 : TheoryEntails V ({(⊤ : Language.empty.Sentence)} : Language.empty.Theory) :=
      theoryEntails_of_isTautological V htop
    simp only [h1, h2, h3, false_and, not_false_eq_true, and_self, ite_false, ite_true]
  · rw [weightFour_def]
    simp only [hV₂, theoryEntails_refl V, not_true_eq_false, and_false, false_and, ite_false]
  · rw [weightFour_def]
    have h43 : TheoryEntails ({Sentence.cardGe Language.empty 4} : Language.empty.Theory) V :=
      (theoryEntails_cardGe_iff (by omega)).2 (by omega)
    have h34 : ¬ TheoryEntails V ({Sentence.cardGe Language.empty 4} : Language.empty.Theory) := by
      rw [theoryEntails_cardGe_iff (by omega)]; omega
    simp only [not_isInconsistent_cardGe Language.empty 4, h43, h34, not_false_eq_true, and_self,
      ite_false, ite_true]

/-- Exact-value witness showing `weightFive {cardGe 3}` attains all five values `0, 1, 2, 3, 4`
over `Language.empty` (`prop:3,5`). -/
theorem weightFive_attains_values :
    let V : Language.empty.Theory := {Sentence.cardGe Language.empty 3}
    ¬ IsTautological V ∧ ¬ IsInconsistent V ∧
    weightFive V ({⊤} : Language.empty.Theory) = 0 ∧
    weightFive V ({Sentence.cardGe Language.empty 2} : Language.empty.Theory) = 1 ∧
    weightFive V V = 2 ∧
    weightFive V ({Sentence.cardGe Language.empty 4} : Language.empty.Theory) = 3 ∧
    weightFive V ({⊥} : Language.empty.Theory) = 4 := by
  classical
  set V : Language.empty.Theory := {Sentence.cardGe Language.empty 3}
  have hV₁ : ¬ IsTautological V := not_isTautological_cardGe Language.empty (by omega)
  have hV₂ : ¬ IsInconsistent V := not_isInconsistent_cardGe Language.empty 3
  have htop : IsTautological ({(⊤ : Language.empty.Sentence)} : Language.empty.Theory) :=
    isTautological_iff.2 (theoryEntails_refl _)
  have hbot : IsInconsistent ({(⊥ : Language.empty.Sentence)} : Language.empty.Theory) :=
    isInconsistent_def _ ▸ theoryEntails_refl _
  have hnt : ¬ IsTautological ({(⊥ : Language.empty.Sentence)} : Language.empty.Theory) :=
    fun h ↦ not_isInconsistent_of_isTautological h hbot
  refine ⟨hV₁, hV₂, by rw [weightFive_def]; simp only [htop, ite_true], ?_,
    by rw [weightFive_def]; simp only [hV₁, hV₂, theoryEntails_refl V, not_true_eq_false,
      and_false, false_and, ite_false], ?_,
    by rw [weightFive_def]; simp only [hnt, hbot, ite_false, ite_true]⟩
  · rw [weightFive_def]
    have h23 : ¬ TheoryEntails ({Sentence.cardGe Language.empty 2} : Language.empty.Theory) V := by
      rw [theoryEntails_cardGe_iff (by omega)]; omega
    have h32 : TheoryEntails V ({Sentence.cardGe Language.empty 2} : Language.empty.Theory) :=
      (theoryEntails_cardGe_iff (by omega)).2 (by omega)
    simp only [not_isTautological_cardGe Language.empty (n := 2) (by omega),
      not_isInconsistent_cardGe Language.empty 2, h23, h32, false_and, not_false_eq_true,
      and_self, ite_false, ite_true]
  · rw [weightFive_def]
    have h43 : TheoryEntails ({Sentence.cardGe Language.empty 4} : Language.empty.Theory) V :=
      (theoryEntails_cardGe_iff (by omega)).2 (by omega)
    have h34 : ¬ TheoryEntails V ({Sentence.cardGe Language.empty 4} : Language.empty.Theory) := by
      rw [theoryEntails_cardGe_iff (by omega)]; omega
    simp only [not_isTautological_cardGe Language.empty (n := 4) (by omega),
      not_isInconsistent_cardGe Language.empty 4, h43, h34, not_false_eq_true, and_self,
      ite_false, ite_true]

end FinitelyManyWeights

/-! ### §3: The Equivalence Principle, `sigmaSeq`, and `weightV` -/

section EquivalencePrinciple

universe u v

variable {L : Language.{u, v}}

/-- Equivalent contrapositive form of `HP⁻¹`: `W U ≤ W T → T ⊢ U` (§3, L502–503). -/
theorem satisfiesHPInv_iff_le {W : L.Theory → ℝ} :
    SatisfiesHPInv W ↔ ∀ T U : L.Theory, W U ≤ W T → TheoryEntails T U := by
  constructor
  · intro h T U hle; by_contra hnt
    exact absurd hle (not_le_of_gt (satisfiesHPInv_iff.1 h T U hnt))
  · intro h; rw [satisfiesHPInv_iff]; intro T U hnt; by_contra hle; push Not at hle
    exact hnt (h T U hle)

/-- No real-valued weighing can satisfy `HP⁻¹` whenever two incomparable theories exist
(§3, L500–508). -/
theorem not_satisfiesHPInv_of_exists_incomparable (W : L.Theory → ℝ)
    (hinc : ∃ T U : L.Theory, ¬ TheoryEntails T U ∧ ¬ TheoryEntails U T) :
    ¬ SatisfiesHPInv W := by
  intro hInv; obtain ⟨T, U, hTU, hUT⟩ := hinc
  rcases le_total (W T) (W U) with hle | hle
  · exact hUT (satisfiesHPInv_iff_le.1 hInv U T hle)
  · exact hTU (satisfiesHPInv_iff_le.1 hInv T U hle)

/-- The sentence `∀ x ∀ y (x = y)` in any first-order language `L` (§3, L505). -/
def allEqSentence (L : Language.{u, v}) : L.Sentence :=
  ∀' ∀' ((&0 : L.Term (Empty ⊕ Fin 2)) =' &1)

/-- Over any first-order language `L`, `{∀ x ∀ y (x = y)}` and `{¬ ∀ x ∀ y (x = y)}` are
deductively incomparable (distinguished by size-1 and size-2 structures, §3 L505). -/
theorem incomparable_allEqSentence (L : Language.{u, v}) :
    ¬ TheoryEntails ({allEqSentence L} : L.Theory) {∼ (allEqSentence L)} ∧
    ¬ TheoryEntails ({∼ (allEqSentence L)} : L.Theory) {allEqSentence L} := by
  constructor
  · intro h
    let _ : L.Structure (ULift.{max u v} Unit) := trivialStructure L _
    have h1 : (ULift.{max u v} Unit) ⊨ allEqSentence L := by
      simp only [allEqSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_bdEqual]
      intro _ _; exact Subsingleton.elim _ _
    have hM : (ULift.{max u v} Unit) ⊨ ({allEqSentence L} : L.Theory) :=
      (Theory.model_iff _).2 fun _ hψ ↦ by rwa [Set.mem_singleton_iff.1 hψ]
    exact ((Theory.model_iff _).1 (model_of_theoryEntails h hM)) _ (Set.mem_singleton _) h1
  · intro h
    let _ : L.Structure (ULift.{max u v} Bool) := trivialStructure L _
    have h2 : ¬ ((ULift.{max u v} Bool) ⊨ allEqSentence L) := by
      intro hall
      simp only [allEqSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_bdEqual] at hall
      have hbf := hall (ULift.up false) (ULift.up true)
      simp [Fin.snoc] at hbf
    have hM : (ULift.{max u v} Bool) ⊨ ({∼ (allEqSentence L)} : L.Theory) :=
      (Theory.model_iff _).2 fun _ hψ ↦ by rw [Set.mem_singleton_iff.1 hψ]; exact h2
    exact h2 (((Theory.model_iff _).1 (model_of_theoryEntails h hM)) _ (Set.mem_singleton _))

/-- No real-valued weighing on any first-order language satisfies `HP⁻¹` (§3, L500–508). -/
theorem not_satisfiesHPInv (W : L.Theory → ℝ) : ¬ SatisfiesHPInv W :=
  not_satisfiesHPInv_of_exists_incomparable W
    ⟨{allEqSentence L}, {∼ (allEqSentence L)}, incomparable_allEqSentence L⟩

/-- `T ⊢ U` iff `U ⊆ T^⊢` (§3, L511). -/
theorem theoryEntails_iff_subset_deductiveClosure (T U : L.Theory) :
    TheoryEntails T U ↔ U ⊆ deductiveClosure T := by
  simp only [theoryEntails_iff, Set.subset_def, mem_deductiveClosure_iff]

/-- `T ⊢ U` iff `U^⊢ ⊆ T^⊢` (§3, L511). -/
theorem theoryEntails_iff_deductiveClosure_superset (T U : L.Theory) :
    TheoryEntails T U ↔ deductiveClosure U ⊆ deductiveClosure T := by
  constructor
  · intro hTU ψ hψ
    exact mem_deductiveClosure_iff.2 (theoryEntails_singleton_iff.1
      (theoryEntails_trans hTU (theoryEntails_singleton_iff.2 (mem_deductiveClosure_iff.1 hψ))))
  · intro hsub; rw [theoryEntails_iff]
    exact fun _ hψ ↦ mem_deductiveClosure_iff.1 (hsub (mem_deductiveClosure_iff.2 (.ax hψ)))

/-- `sigmaSeq` satisfies `HP + HP⁻¹` with respect to `seqLe` (`prop:sigma`). -/
theorem theoryEntails_iff_seqLe_sigmaSeq {ψ : ℕ → L.Sentence} (hψ : Function.Surjective ψ)
    (T U : L.Theory) :
    TheoryEntails T U ↔ seqLe (sigmaSeq ψ U) (sigmaSeq ψ T) := by
  constructor
  · intro hTU; rw [seqLe_iff]; intro n
    by_cases hU : U.Provable (ψ n)
    · have hT := theoryEntails_singleton_iff.1
        (theoryEntails_trans hTU (theoryEntails_singleton_iff.2 hU))
      rw [sigmaSeq_eq_one_iff.2 hU, sigmaSeq_eq_one_iff.2 hT]
    · rw [sigmaSeq_eq_zero_iff.2 hU]
      rcases sigmaSeq_zero_or_one ψ T n with h0 | h1 <;> linarith
  · intro hle; rw [theoryEntails_iff]; intro φ hφ
    obtain ⟨n, rfl⟩ := hψ φ
    have hle_n : 1 ≤ sigmaSeq ψ T n := (sigmaSeq_eq_one_iff.2 (.ax hφ)) ▸ (seqLe_iff.1 hle n)
    rcases sigmaSeq_zero_or_one ψ T n with h0 | h1
    · linarith
    · exact sigmaSeq_eq_one_iff.1 h1

private lemma sigmaSeq_not_eventually_zero {ψ : ℕ → L.Sentence} (hψ : Function.Bijective ψ)
    (T : L.Theory) (N : ℕ) : ∃ n ≥ N, sigmaSeq ψ T n = 1 := by
  have hinf : {n : ℕ | (∅ : L.Theory).Provable (ψ n)}.Infinite :=
    (exists_infinitely_many_tautologies L).preimage (fun _ _ ↦ hψ.surjective _)
  obtain ⟨n, hn, hge⟩ := hinf.exists_gt N
  exact ⟨n, le_of_lt hge, sigmaSeq_eq_one_iff.2 (Theory.Provable.mono (Set.empty_subset T) hn)⟩

/-- `sigmaSeq ψ T` is eventually constant iff it is identically `1` iff `T` is inconsistent
(`lem`). -/
theorem sigmaSeq_eventually_const_iff {ψ : ℕ → L.Sentence} (hψ : Function.Bijective ψ)
    (T : L.Theory) :
    ((∃ c : ℝ, ∃ N : ℕ, ∀ n ≥ N, sigmaSeq ψ T n = c) ↔ ∀ n : ℕ, sigmaSeq ψ T n = 1) ∧
    ((∀ n : ℕ, sigmaSeq ψ T n = 1) ↔ IsInconsistent T) := by
  have hall_iff : (∀ n : ℕ, sigmaSeq ψ T n = 1) ↔ IsInconsistent T := by
    constructor
    · intro hall; obtain ⟨n, hn⟩ := hψ.surjective (⊥ : L.Sentence)
      rw [isInconsistent_iff, ← hn]; exact sigmaSeq_eq_one_iff.1 (hall n)
    · intro hinc n
      exact sigmaSeq_eq_one_iff.2
        (theoryEntails_iff.1 (theoryEntails_of_isInconsistent hinc {ψ n}) (ψ n)
          (Set.mem_singleton _))
  refine ⟨⟨?_, fun h ↦ ⟨1, 0, fun n _ ↦ h n⟩⟩, hall_iff⟩
  rintro ⟨c, N, hN⟩
  have hN_val := sigmaSeq_zero_or_one ψ T N
  rw [hN N le_rfl] at hN_val
  rcases hN_val with rfl | rfl
  · obtain ⟨n, hn, h1⟩ := sigmaSeq_not_eventually_zero hψ T N
    linarith [hN n hn]
  · rw [hall_iff]
    have hinf : {n : ℕ | ({ψ n} : L.Theory).Provable (⊥ : L.Sentence)}.Infinite :=
      (exists_infinitely_many_contradictions L).preimage (fun _ _ ↦ hψ.surjective _)
    obtain ⟨n, hn, hge⟩ := hinf.exists_gt N
    have hTn : T.Provable (ψ n) := sigmaSeq_eq_one_iff.1 (hN n (le_of_lt hge))
    exact isInconsistent_def _ ▸
      theoryEntails_trans (theoryEntails_singleton_iff.2 hTn) (theoryEntails_singleton_iff.2 hn)

/-- Converse of `EP` (`EP⁻¹`) follows from `HP` (§3, L590). -/
theorem SatisfiesHP.theoryEquiv_eq {W : L.Theory → ℝ} (hW : SatisfiesHP W)
    {T U : L.Theory} (h : TheoryEquiv T U) : W T = W U := by
  obtain ⟨hTU, hUT⟩ := theoryEquiv_iff.1 h
  exact le_antisymm (satisfiesHP_iff_le.1 hW U T hUT) (satisfiesHP_iff_le.1 hW T U hTU)

/-- `EP` follows from `HP⁻¹` (§3, L590). -/
theorem SatisfiesEP.of_satisfiesHPInv {W : L.Theory → ℝ} (hW : SatisfiesHPInv W) :
    SatisfiesEP W :=
  satisfiesEP_iff.2 fun T U heq ↦ theoryEquiv_iff.2
    ⟨satisfiesHPInv_iff_le.1 hW T U (le_of_eq heq.symm),
      satisfiesHPInv_iff_le.1 hW U T (le_of_eq heq)⟩

/-- Abstract Chaitin characteristic constant (`rem0`, L596–598): if `C_T` is the least `c : ℕ`
such that `∀ w, T ⊬ P w c`, then `C_U > C_T` implies `T ⊬ U`. -/
theorem chaitinCharConst_satisfiesHP {α : Type*} (P : α → ℕ → L.Sentence)
    {T U : L.Theory}
    (hT : ∃ c : ℕ, ∀ w : α, ¬ T.Provable (P w c))
    (hU : ∃ c : ℕ, ∀ w : α, ¬ U.Provable (P w c)) :
    by classical exact Nat.find hU > Nat.find hT → ¬ TheoryEntails T U := by
  classical
  intro hgt hTU
  have hnot := Nat.find_min hU hgt; push Not at hnot
  obtain ⟨w, hwU⟩ := hnot
  exact Nat.find_spec hT w (theoryEntails_singleton_iff.1
    (theoryEntails_trans hTU (theoryEntails_singleton_iff.2 hwU)))

/-- No integer-valued weighing can satisfy both `HP` and `EP` when there is an infinite family of
pairwise non-equivalent theories bounded between two theories (`rem0`, L598). -/
theorem not_satisfiesHP_and_EP_of_intValued_of_chain (W : L.Theory → ℤ)
    {T₀ T₁ : L.Theory} {f : ℕ → L.Theory}
    (hlow : ∀ k : ℕ, TheoryEntails (f k) T₀)
    (hhigh : ∀ k : ℕ, TheoryEntails T₁ (f k))
    (hne : ∀ i j : ℕ, i ≠ j → ¬ TheoryEquiv (f i) (f j)) :
    ¬ (SatisfiesHP (fun T ↦ (W T : ℝ)) ∧ SatisfiesEP (fun T ↦ (W T : ℝ))) := by
  rintro ⟨hHP, hEP⟩
  have hbound : ∀ k : ℕ, W T₀ ≤ W (f k) ∧ W (f k) ≤ W T₁ := fun k ↦
    ⟨by exact_mod_cast satisfiesHP_iff_le.1 hHP (f k) T₀ (hlow k),
      by exact_mod_cast satisfiesHP_iff_le.1 hHP T₁ (f k) (hhigh k)⟩
  have hinj : Function.Injective (fun k ↦ W (f k)) := fun i j hij ↦ by
    by_contra hne_ij
    exact hne i j hne_ij (satisfiesEP_iff.1 hEP (f i) (f j) (by exact_mod_cast hij))
  exact (Set.infinite_range_of_injective hinj)
    ((Set.finite_Icc (W T₀) (W T₁)).subset fun _ ⟨k, hk⟩ ↦ hk ▸ hbound k)

/-- Concrete `rem0` over any first-order language `L` (including `Language.empty`): using the
chain `{Sentence.cardGe L (k + 2)}`, no integer-valued weighing satisfies both `HP` and `EP`. -/
theorem not_satisfiesHP_and_EP_of_intValued (W : L.Theory → ℤ) :
    ¬ (SatisfiesHP (fun T ↦ (W T : ℝ)) ∧ SatisfiesEP (fun T ↦ (W T : ℝ))) := by
  let f : ℕ → L.Theory := fun k ↦ {Sentence.cardGe L (k + 2)}
  let T₁ : L.Theory := {φ : L.Sentence | ∃ k : ℕ, φ = Sentence.cardGe L (k + 2)}
  refine not_satisfiesHP_and_EP_of_intValued_of_chain W (T₀ := ({⊤} : L.Theory)) (T₁ := T₁)
    (f := f)
    (fun k ↦ theoryEntails_of_isTautological (f k) (isTautological_iff.2 (theoryEntails_refl _)))
    (fun k ↦ theoryEntails_of_subset fun _ hφ ↦ ⟨k, Set.mem_singleton_iff.1 hφ⟩) ?_
  intro i j hij heq
  obtain ⟨h1', h2'⟩ := theoryEquiv_iff.1 heq
  have h1 : j + 2 ≤ i + 2 := (theoryEntails_cardGe_iff (by omega)).1 h1'
  have h2 : i + 2 ≤ j + 2 := (theoryEntails_cardGe_iff (by omega)).1 h2'
  omega

/-- No `ℕ`-valued weighing satisfies both `HP` and `EP` over any first-order language `L`
(`rem0`, L598). -/
theorem not_satisfiesHP_and_EP_of_natValued (W : L.Theory → ℕ) :
    ¬ (SatisfiesHP (fun T ↦ (W T : ℝ)) ∧ SatisfiesEP (fun T ↦ (W T : ℝ))) := by
  simpa using not_satisfiesHP_and_EP_of_intValued (fun T : L.Theory ↦ (W T : ℤ))

private lemma summable_two_inv_pow_succ : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) := by
  simpa [pow_succ'] using
    (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left (2 : ℝ)⁻¹

private lemma summable_weightV_term (ψ : ℕ → L.Sentence) (T : L.Theory) :
    Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * sigmaSeq ψ T n) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) summable_two_inv_pow_succ
  · rcases sigmaSeq_zero_or_one ψ T n with h | h <;> rw [h] <;> positivity
  · rcases sigmaSeq_zero_or_one ψ T n with h | h <;> rw [h] <;> simp

private lemma tsum_two_inv_pow_tail (m : ℕ) :
    (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + (m + 1) + 1)) = (2 : ℝ)⁻¹ ^ (m + 1) := by
  have hrew : (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + (m + 1) + 1)) =
      fun k : ℕ ↦ ((2 : ℝ)⁻¹ ^ (m + 1) * (2 : ℝ)⁻¹) * (2 : ℝ)⁻¹ ^ k := funext fun _ ↦ by ring
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

/-- The binary series weighing `weightV ψ` satisfies `HP` (`thm:wdash`). -/
theorem weightV_satisfiesHP (ψ : ℕ → L.Sentence) : SatisfiesHP (weightV ψ) := by
  rw [satisfiesHP_iff_le]; intro T U hTU; rw [weightV_def, weightV_def]
  refine (summable_weightV_term ψ U).tsum_le_tsum (fun n ↦ ?_) (summable_weightV_term ψ T)
  have hle : sigmaSeq ψ U n ≤ sigmaSeq ψ T n := by
    by_cases hU : U.Provable (ψ n)
    · have hT := theoryEntails_singleton_iff.1
        (theoryEntails_trans hTU (theoryEntails_singleton_iff.2 hU))
      rw [sigmaSeq_eq_one_iff.2 hU, sigmaSeq_eq_one_iff.2 hT]
    · rw [sigmaSeq_eq_zero_iff.2 hU]
      rcases sigmaSeq_zero_or_one ψ T n with h0 | h1 <;> linarith
  exact mul_le_mul_of_nonneg_left hle (by positivity)

private lemma weightV_lt_of_first_diff {ψ : ℕ → L.Sentence} (hψ : Function.Bijective ψ)
    {T U : L.Theory} {m : ℕ}
    (hpre : ∀ i < m, sigmaSeq ψ T i = sigmaSeq ψ U i)
    (hTm : sigmaSeq ψ T m = 0) (hUm : sigmaSeq ψ U m = 1) :
    weightV ψ T < weightV ψ U := by
  have hsT := summable_weightV_term ψ T
  have hsU := summable_weightV_term ψ U
  rw [weightV_def, weightV_def, ← hsT.sum_add_tsum_nat_add (m + 1),
    ← hsU.sum_add_tsum_nat_add (m + 1), Finset.sum_range_succ, Finset.sum_range_succ]
  have hsum_eq :
      ∑ i ∈ Finset.range m, (2 : ℝ)⁻¹ ^ (i + 1) * sigmaSeq ψ T i =
      ∑ i ∈ Finset.range m, (2 : ℝ)⁻¹ ^ (i + 1) * sigmaSeq ψ U i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hpre i (Finset.mem_range.1 hi)]
  have htailT :
      (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + (m + 1) + 1) * sigmaSeq ψ T (k + (m + 1))) ≤
        (2 : ℝ)⁻¹ ^ (m + 1) := by
    rw [← tsum_two_inv_pow_tail m]
    refine (hsT.comp_injective (add_left_injective (m + 1))).tsum_le_tsum (fun k ↦ ?_)
      (summable_two_inv_pow_succ.comp_injective (add_left_injective (m + 1)))
    rcases sigmaSeq_zero_or_one ψ T (k + (m + 1)) with h | h <;> rw [h] <;> simp
  obtain ⟨n₀, hn₀, hUn₀⟩ := sigmaSeq_not_eventually_zero hψ U (m + 1)
  have htailU :
      0 < ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + (m + 1) + 1) * sigmaSeq ψ U (k + (m + 1)) := by
    let k₀ : ℕ := n₀ - (m + 1)
    have hterm_pos :
        0 < (2 : ℝ)⁻¹ ^ (k₀ + (m + 1) + 1) * sigmaSeq ψ U (k₀ + (m + 1)) := by
      rw [Nat.sub_add_cancel hn₀, hUn₀, mul_one]; positivity
    refine lt_of_lt_of_le hterm_pos ?_
    exact (hsU.comp_injective (add_left_injective (m + 1))).le_tsum k₀ fun k _ ↦ by
      dsimp only [Function.comp_apply]
      rcases sigmaSeq_zero_or_one ψ U (k + (m + 1)) with h | h <;> rw [h] <;> positivity
  rw [hsum_eq, hTm, hUm]; linarith

/-- The binary series weighing `weightV ψ` satisfies `EP` for any bijective sentence enumeration
`ψ` (`thm:wdash`). -/
theorem weightV_satisfiesEP {ψ : ℕ → L.Sentence} (hψ : Function.Bijective ψ) :
    SatisfiesEP (weightV ψ) := by
  rw [satisfiesEP_iff]; intro T U heq
  have hseq : ∀ n : ℕ, sigmaSeq ψ T n = sigmaSeq ψ U n := by
    by_contra hne; push Not at hne; classical
    let m : ℕ := Nat.find hne
    have hm_ne : sigmaSeq ψ T m ≠ sigmaSeq ψ U m := Nat.find_spec hne
    have hpre : ∀ i < m, sigmaSeq ψ T i = sigmaSeq ψ U i := fun i hi ↦ by
      by_contra h; exact Nat.find_min hne hi h
    rcases sigmaSeq_zero_or_one ψ T m with hTm | hTm <;>
      rcases sigmaSeq_zero_or_one ψ U m with hUm | hUm
    · exact hm_ne (hTm.trans hUm.symm)
    · exact absurd heq (ne_of_lt (weightV_lt_of_first_diff hψ hpre hTm hUm))
    · exact absurd heq.symm
        (ne_of_lt (weightV_lt_of_first_diff hψ (fun i hi ↦ (hpre i hi).symm) hUm hTm))
    · exact hm_ne (hTm.trans hUm.symm)
  exact theoryEquiv_iff.2
    ⟨(theoryEntails_iff_seqLe_sigmaSeq hψ.surjective T U).2
        (seqLe_iff.2 fun n ↦ le_of_eq (hseq n).symm),
      (theoryEntails_iff_seqLe_sigmaSeq hψ.surjective U T).2
        (seqLe_iff.2 fun n ↦ le_of_eq (hseq n))⟩

end EquivalencePrinciple

/-! ### §3.1: Generalized Series Weightings `V^{<a,b>}_α` (`thm:onwdash`) -/

section GeneralizedSeries

universe u v

variable {L : Language.{u, v}}

/-- Analogue of `prop:sigma` for `sigmaAB`: when `a < b` and `ψ` is surjective, `T ⊢ U` iff
`σ^{<a,b>}(U) ⊑ σ^{<a,b>}(T)` (`thm:onwdash`, L734–738). -/
theorem theoryEntails_iff_sigmaAB_le {ψ : ℕ → L.Sentence} (hψ : Function.Surjective ψ)
    {a b : ℝ} (hab : a < b) (T U : L.Theory) :
    TheoryEntails T U ↔ seqLe (sigmaAB ψ a b U) (sigmaAB ψ a b T) := by
  constructor
  · intro hTU; rw [seqLe_iff]; intro n
    by_cases hU : U.Provable (ψ n)
    · have hT := theoryEntails_singleton_iff.1
        (theoryEntails_trans hTU (theoryEntails_singleton_iff.2 hU))
      rw [sigmaAB_of_provable hU, sigmaAB_of_provable hT]
    · rw [sigmaAB_of_not_provable hU]
      by_cases hT : T.Provable (ψ n)
      · rw [sigmaAB_of_provable hT]; exact le_of_lt hab
      · rw [sigmaAB_of_not_provable hT]
  · intro hle; rw [theoryEntails_iff]; intro φ hφ
    obtain ⟨n, rfl⟩ := hψ φ
    have hU := sigmaAB_of_provable (ψ := ψ) (a := a) (b := b) (.ax hφ)
    by_contra hT
    have hle_n := seqLe_iff.1 hle n
    rw [hU, sigmaAB_of_not_provable hT] at hle_n
    linarith

private lemma summable_weightVAB_term (ψ : ℕ → L.Sentence) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {α : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α n) (hα_sum : Summable α) (T : L.Theory) :
    Summable (fun n : ℕ ↦ α n * sigmaAB ψ a b T n) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) (hα_sum.mul_right b)
  · by_cases h : T.Provable (ψ n)
    · rw [sigmaAB_of_provable h]; exact mul_nonneg (le_of_lt (hα_pos n)) (by linarith)
    · rw [sigmaAB_of_not_provable h]; exact mul_nonneg (le_of_lt (hα_pos n)) ha
  · by_cases h : T.Provable (ψ n)
    · rw [sigmaAB_of_provable h]
    · rw [sigmaAB_of_not_provable h]
      exact mul_le_mul_of_nonneg_left (le_of_lt hab) (le_of_lt (hα_pos n))

/-- The generalized series weighing `weightVAB ψ a b α` satisfies `HP` (`thm:onwdash`). -/
theorem weightVAB_satisfiesHP (ψ : ℕ → L.Sentence) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {α : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α n) (hα_sum : Summable α) :
    SatisfiesHP (weightVAB ψ a b α) := by
  rw [satisfiesHP_iff_le]; intro T U hTU; rw [weightVAB_def, weightVAB_def]
  refine (summable_weightVAB_term ψ ha hab hα_pos hα_sum U).tsum_le_tsum (fun n ↦ ?_)
    (summable_weightVAB_term ψ ha hab hα_pos hα_sum T)
  have hle : sigmaAB ψ a b U n ≤ sigmaAB ψ a b T n := by
    by_cases hU : U.Provable (ψ n)
    · have hT := theoryEntails_singleton_iff.1
        (theoryEntails_trans hTU (theoryEntails_singleton_iff.2 hU))
      rw [sigmaAB_of_provable hU, sigmaAB_of_provable hT]
    · rw [sigmaAB_of_not_provable hU]
      by_cases hT : T.Provable (ψ n)
      · rw [sigmaAB_of_provable hT]; exact le_of_lt hab
      · rw [sigmaAB_of_not_provable hT]
  exact mul_le_mul_of_nonneg_left hle (le_of_lt (hα_pos n))

private lemma weightVAB_lt_of_first_diff {ψ : ℕ → L.Sentence}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {α : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α n) (hα_sum : Summable α)
    (hfast : ∀ n : ℕ, (∑' i : ℕ, α (n + 1 + i)) < α n * (1 - a / b))
    {T U : L.Theory} {m : ℕ}
    (hpre : ∀ i < m, sigmaAB ψ a b T i = sigmaAB ψ a b U i)
    (hTm : sigmaAB ψ a b T m = a) (hUm : sigmaAB ψ a b U m = b) :
    weightVAB ψ a b α T < weightVAB ψ a b α U := by
  have hsT := summable_weightVAB_term ψ ha hab hα_pos hα_sum T
  have hsU := summable_weightVAB_term ψ ha hab hα_pos hα_sum U
  have hb_pos : 0 < b := lt_of_le_of_lt ha hab
  rw [weightVAB_def, weightVAB_def, ← hsT.sum_add_tsum_nat_add (m + 1),
    ← hsU.sum_add_tsum_nat_add (m + 1), Finset.sum_range_succ, Finset.sum_range_succ]
  have hsum_eq :
      ∑ i ∈ Finset.range m, α i * sigmaAB ψ a b T i =
      ∑ i ∈ Finset.range m, α i * sigmaAB ψ a b U i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hpre i (Finset.mem_range.1 hi)]
  have htailT :
      (∑' i : ℕ, α (i + (m + 1)) * sigmaAB ψ a b T (i + (m + 1))) ≤
        (∑' i : ℕ, α (m + 1 + i)) * b := by
    rw [← tsum_mul_right]
    refine (hsT.comp_injective (add_left_injective (m + 1))).tsum_le_tsum (fun i ↦ ?_)
      ((hα_sum.comp_injective (add_right_injective (m + 1))).mul_right b)
    rw [add_comm i (m + 1)]
    by_cases h : T.Provable (ψ (m + 1 + i))
    · rw [sigmaAB_of_provable h]
    · rw [sigmaAB_of_not_provable h]
      exact mul_le_mul_of_nonneg_left (le_of_lt hab) (le_of_lt (hα_pos _))
  have hfast_b : (∑' i : ℕ, α (m + 1 + i)) * b < α m * (b - a) := by
    have hmul := mul_lt_mul_of_pos_right (hfast m) hb_pos
    have hrhs : α m * (1 - a / b) * b = α m * (b - a) := by field_simp
    linarith
  have htailU : 0 ≤ ∑' i : ℕ, α (i + (m + 1)) * sigmaAB ψ a b U (i + (m + 1)) :=
    tsum_nonneg fun i ↦ by
      by_cases h : U.Provable (ψ (i + (m + 1)))
      · rw [sigmaAB_of_provable h]; exact mul_nonneg (le_of_lt (hα_pos _)) (le_of_lt hb_pos)
      · rw [sigmaAB_of_not_provable h]; exact mul_nonneg (le_of_lt (hα_pos _)) ha
  rw [hsum_eq, hTm, hUm]; linarith

/-- The generalized series weighing `weightVAB ψ a b α` satisfies `EP` under the fast-convergence
condition `∑_{i > n} α_i < α_n (1 - a/b)` (`thm:onwdash`). -/
theorem weightVAB_satisfiesEP {ψ : ℕ → L.Sentence} (hψ : Function.Surjective ψ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {α : ℕ → ℝ} (hα_pos : ∀ n : ℕ, 0 < α n) (hα_sum : Summable α)
    (hfast : ∀ n : ℕ, (∑' i : ℕ, α (n + 1 + i)) < α n * (1 - a / b)) :
    SatisfiesEP (weightVAB ψ a b α) := by
  rw [satisfiesEP_iff]; intro T U heq
  have hseq : ∀ n : ℕ, sigmaAB ψ a b T n = sigmaAB ψ a b U n := by
    by_contra hne; push Not at hne; classical
    let m : ℕ := Nat.find hne
    have hm_ne : sigmaAB ψ a b T m ≠ sigmaAB ψ a b U m := Nat.find_spec hne
    have hpre : ∀ i < m, sigmaAB ψ a b T i = sigmaAB ψ a b U i := fun i hi ↦ by
      by_contra h; exact Nat.find_min hne hi h
    by_cases hTm : T.Provable (ψ m) <;> by_cases hUm : U.Provable (ψ m)
    · exact hm_ne (by rw [sigmaAB_of_provable hTm, sigmaAB_of_provable hUm])
    · exact absurd heq.symm (ne_of_lt (weightVAB_lt_of_first_diff ha hab hα_pos hα_sum hfast
        (fun i hi ↦ (hpre i hi).symm) (sigmaAB_of_not_provable hUm) (sigmaAB_of_provable hTm)))
    · exact absurd heq (ne_of_lt (weightVAB_lt_of_first_diff ha hab hα_pos hα_sum hfast
        hpre (sigmaAB_of_not_provable hTm) (sigmaAB_of_provable hUm)))
    · exact hm_ne (by rw [sigmaAB_of_not_provable hTm, sigmaAB_of_not_provable hUm])
  exact theoryEquiv_iff.2
    ⟨(theoryEntails_iff_sigmaAB_le hψ hab T U).2 (seqLe_iff.2 fun n ↦ le_of_eq (hseq n).symm),
      (theoryEntails_iff_sigmaAB_le hψ hab U T).2 (seqLe_iff.2 fun n ↦ le_of_eq (hseq n))⟩

private lemma tsum_inv_pow_succ {c : ℝ} (hc : 1 < c) :
    (∑' n : ℕ, c⁻¹ ^ (n + 1)) = (c - 1)⁻¹ := by
  have hc0 : 0 < c := by linarith
  have hinv_lt : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
  have hrew : (fun n : ℕ ↦ c⁻¹ ^ (n + 1)) = fun n : ℕ ↦ c⁻¹ * c⁻¹ ^ n := funext fun _ ↦ by ring
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hinv_lt]
  field_simp

/-- The geometric sequence `α_n = c⁻¹ ^ (n + 1)` satisfies the fast-convergence condition of
`def:wab` whenever `c > 1 + b / (b - a)` (L711). -/
theorem geom_fast_convergent {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hc : 1 + b / (b - a) < c) :
    (∀ n : ℕ, 0 < c⁻¹ ^ (n + 1)) ∧
    Summable (fun n : ℕ ↦ c⁻¹ ^ (n + 1)) ∧
    (∀ n : ℕ, (∑' i : ℕ, c⁻¹ ^ (n + 1 + i + 1)) < c⁻¹ ^ (n + 1) * (1 - a / b)) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hratio : 1 ≤ b / (b - a) := (one_le_div hba).2 (by linarith)
  have hc1 : 1 < c := by linarith
  have hinv_lt : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc1
  refine ⟨fun _ ↦ by positivity, ?_, fun n ↦ ?_⟩
  · simpa [pow_succ'] using (summable_geometric_of_lt_one (by positivity) hinv_lt).mul_left c⁻¹
  · have hrew : (fun i : ℕ ↦ c⁻¹ ^ (n + 1 + i + 1)) =
        fun i : ℕ ↦ c⁻¹ ^ (n + 1) * c⁻¹ ^ (i + 1) := funext fun _ ↦ by
      rw [← pow_add, Nat.add_assoc]
    rw [hrew, tsum_mul_left, tsum_inv_pow_succ hc1]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    rw [show 1 - a / b = (b - a) / b by field_simp, inv_eq_one_div,
      div_lt_div_iff₀ (by linarith : 0 < c - 1) hb]
    have hmul := (div_lt_iff₀ hba).1 (by linarith : b / (b - a) < c - 1)
    linarith

/-- Whenever `0 ≤ a ≤ b - 1 < c - 2`, the geometric weighting `weightVAB ψ a b (c⁻¹ ^ (· + 1))`
satisfies both `HP` and `EP` and maps every theory into `(0, 1)` (§3.1, L776). -/
theorem weightVAB_geom_mem_Ioo {ψ : ℕ → L.Sentence} (hψ : Function.Surjective ψ)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b - 1) (hbc : b - 1 < c - 2) :
    SatisfiesHP (weightVAB ψ a b (fun n ↦ c⁻¹ ^ (n + 1))) ∧
    SatisfiesEP (weightVAB ψ a b (fun n ↦ c⁻¹ ^ (n + 1))) ∧
    ∀ T : L.Theory, weightVAB ψ a b (fun n ↦ c⁻¹ ^ (n + 1)) T ∈ Set.Ioo (0 : ℝ) 1 := by
  have hab_lt : a < b := by linarith
  have hb : 0 < b := by linarith
  have hfast_c : 1 + b / (b - a) < c := by
    have hdiv : b / (b - a) ≤ b := div_le_self (le_of_lt hb) (by linarith)
    linarith
  have hc1 : 1 < c := by linarith
  obtain ⟨hpos, hsum, hfast⟩ := geom_fast_convergent ha hab_lt hfast_c
  refine ⟨weightVAB_satisfiesHP ψ ha hab_lt hpos hsum,
    weightVAB_satisfiesEP hψ ha hab_lt hpos hsum hfast, fun T ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨n₀, hn₀⟩ := hψ (⊤ : L.Sentence)
    have hterm_pos : 0 < c⁻¹ ^ (n₀ + 1) * sigmaAB ψ a b T n₀ := by
      rw [sigmaAB_of_provable (hn₀ ▸ Theory.provable_top T)]
      exact mul_pos (hpos n₀) hb
    rw [weightVAB_def]
    refine lt_of_lt_of_le hterm_pos
      ((summable_weightVAB_term ψ ha hab_lt hpos hsum T).le_tsum n₀ fun n _ ↦ ?_)
    by_cases h : T.Provable (ψ n)
    · rw [sigmaAB_of_provable h]; exact mul_nonneg (le_of_lt (hpos n)) (le_of_lt hb)
    · rw [sigmaAB_of_not_provable h]; exact mul_nonneg (le_of_lt (hpos n)) ha
  · rw [weightVAB_def]
    calc
      (∑' n : ℕ, c⁻¹ ^ (n + 1) * sigmaAB ψ a b T n) ≤ ∑' n : ℕ, c⁻¹ ^ (n + 1) * b := by
        refine (summable_weightVAB_term ψ ha hab_lt hpos hsum T).tsum_le_tsum (fun n ↦ ?_)
          (hsum.mul_right b)
        by_cases h : T.Provable (ψ n)
        · rw [sigmaAB_of_provable h]
        · rw [sigmaAB_of_not_provable h]
          exact mul_le_mul_of_nonneg_left (le_of_lt hab_lt) (le_of_lt (hpos n))
      _ = (c - 1)⁻¹ * b := by rw [tsum_mul_right, tsum_inv_pow_succ hc1]
      _ < 1 := by rw [inv_mul_lt_iff₀ (by linarith)]; linarith

/-- Concrete `(0, 1)`-valued `HP + EP` weighting witness `a = 2, b = 4, c = 7` (§3.1, L776). -/
theorem weightVAB_example_2_4_7 {ψ : ℕ → L.Sentence} (hψ : Function.Surjective ψ) :
    SatisfiesHP (weightVAB ψ 2 4 (fun n ↦ (7 : ℝ)⁻¹ ^ (n + 1))) ∧
    SatisfiesEP (weightVAB ψ 2 4 (fun n ↦ (7 : ℝ)⁻¹ ^ (n + 1))) ∧
    ∀ T : L.Theory, weightVAB ψ 2 4 (fun n ↦ (7 : ℝ)⁻¹ ^ (n + 1)) T ∈ Set.Ioo (0 : ℝ) 1 :=
  weightVAB_geom_mem_Ioo hψ (by norm_num) (by norm_num) (by norm_num)

/-- Footnote witness (§3.1, L776 fn): for `4 ≤ a`, `b = a + 8`, and `2 + a / 8 < c < a`,
`weightVAB ψ a b (c⁻¹ ^ (· + 1))` satisfies `HP + EP` and is strictly greater than `1` on every
theory `T`. -/
theorem weightVAB_geom_gt_one {ψ : ℕ → L.Sentence} (hψ : Function.Surjective ψ)
    {a b c : ℝ} (ha4 : 4 ≤ a) (hb : b = a + 8) (hc_lo : 2 + a / 8 < c) (hc_hi : c < a) :
    SatisfiesHP (weightVAB ψ a b (fun n ↦ c⁻¹ ^ (n + 1))) ∧
    SatisfiesEP (weightVAB ψ a b (fun n ↦ c⁻¹ ^ (n + 1))) ∧
    ∀ T : L.Theory, 1 < weightVAB ψ a b (fun n ↦ c⁻¹ ^ (n + 1)) T := by
  have ha : 0 ≤ a := by linarith
  have hab : a < b := by linarith
  have hfast_c : 1 + b / (b - a) < c := by
    subst hb
    have h : 1 + (a + 8) / (a + 8 - a) = 2 + a / 8 := by ring
    linarith
  have hc1 : 1 < c := by linarith
  obtain ⟨hpos, hsum, hfast⟩ := geom_fast_convergent ha hab hfast_c
  refine ⟨weightVAB_satisfiesHP ψ ha hab hpos hsum,
    weightVAB_satisfiesEP hψ ha hab hpos hsum hfast, fun T ↦ ?_⟩
  rw [weightVAB_def]
  calc
    (1 : ℝ) < (c - 1)⁻¹ * a := by rw [lt_inv_mul_iff₀ (by linarith)]; linarith
    _ = ∑' n : ℕ, c⁻¹ ^ (n + 1) * a := by rw [tsum_mul_right, tsum_inv_pow_succ hc1]
    _ ≤ ∑' n : ℕ, c⁻¹ ^ (n + 1) * sigmaAB ψ a b T n := by
      refine (hsum.mul_right a).tsum_le_tsum (fun n ↦ ?_)
        (summable_weightVAB_term ψ ha hab hpos hsum T)
      by_cases h : T.Provable (ψ n)
      · rw [sigmaAB_of_provable h]
        exact mul_le_mul_of_nonneg_left (le_of_lt hab) (le_of_lt (hpos n))
      · rw [sigmaAB_of_not_provable h]

/-- Concrete `> 1` footnote witness `a = 8, b = 16, c = 7` (§3.1, L776 fn). -/
theorem weightVAB_example_8_16_7 {ψ : ℕ → L.Sentence} (hψ : Function.Surjective ψ) :
    SatisfiesHP (weightVAB ψ 8 16 (fun n ↦ (7 : ℝ)⁻¹ ^ (n + 1))) ∧
    SatisfiesEP (weightVAB ψ 8 16 (fun n ↦ (7 : ℝ)⁻¹ ^ (n + 1))) ∧
    ∀ T : L.Theory, 1 < weightVAB ψ 8 16 (fun n ↦ (7 : ℝ)⁻¹ ^ (n + 1)) T :=
  weightVAB_geom_gt_one hψ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end GeneralizedSeries

end Papers.arxiv_2310_14807

end
