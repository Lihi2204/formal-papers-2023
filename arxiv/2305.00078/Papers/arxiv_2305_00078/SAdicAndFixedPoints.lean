module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibai Aedo, Uwe Grimm, Ian Short, "Forward
   limit sets of semigroups of substitutions", arXiv:2305.00078 (v1),
   https://arxiv.org/abs/2305.00078. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00078.BasicLimitSets
import Mathlib.Data.Fintype.Pigeonhole

/-!
# s-Adic Limits and Fixed-Point Orbit Closures of Substitution Semigroups

Characterizations of forward limit sets of substitution semigroups via s-adic limits and orbits of
fixed points, together with the concrete two-letter fixed-letter counterexample separating the
forward limit set from the s-adic limit set, formalizing Sections 5 and 7 (and the corresponding
main results from Section 1) of Ibai Aedo, Uwe Grimm, and Ian Short, *Forward limit sets of
semigroups of substitutions* (`arXiv:2305.00078v1`).
-/

public section

namespace Papers.arxiv_2305_00078

open Filter Function Set Topology

/-! ### 1. s-Adic Limit Set Characterizations (Sections 1 & 5) -/

section SAdicLimits
variable {A : Type*}

private lemma prefixComp_mem {S : Subsemigroup (Substitution A)} {f : ℕ → Substitution A}
    (hf : ∀ n, f n ∈ S) (n : ℕ) : prefixComp f n ∈ S := by
  induction n with
  | zero => exact hf 0
  | succ n ih => exact mul_mem ih (hf (n + 1))

private lemma prefixComp_add_succ (f : ℕ → Substitution A) (k d : ℕ) :
    prefixComp f (k + 1 + d) = prefixComp f k * prefixComp (fun i ↦ f (k + 1 + i)) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show k + 1 + (d + 1) = (k + 1 + d) + 1 by omega, prefixComp_succ, ih, prefixComp_succ,
      mul_assoc, show k + 1 + d + 1 = k + 1 + (d + 1) by omega]

private lemma prefixComp_const (f : Substitution A) (n : ℕ) :
    prefixComp (fun _ ↦ f) n = f ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [prefixComp_succ, ih, ← pow_succ]

private lemma pow_succ_mem {S : Subsemigroup (Substitution A)} {f : Substitution A} (hf : f ∈ S)
    (n : ℕ) : f ^ (n + 1) ∈ S := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [pow_succ]; exact mul_mem ih hf

private lemma evalSubstWord_ofFn_eq_prefixComp {F : Set (Substitution A)} (g : ℕ → F) (n : ℕ) :
    evalSubstWord F (wordOfList (List.ofFn fun i : Fin (n + 1) ↦ g i) (by simp)) =
      prefixComp (fun k ↦ (g k).1) n := by
  induction n with
  | zero =>
    have hw : wordOfList (List.ofFn fun i : Fin 1 ↦ g i) (by simp) = .of (g 0) :=
      Combinatorics.wordToList_injective (by simp)
    rw [hw, evalSubstWord_of, prefixComp_zero]
  | succ n ih =>
    have hsplit : wordOfList (List.ofFn fun i : Fin (n + 2) ↦ g i) (by simp) =
        wordOfList (List.ofFn fun i : Fin (n + 1) ↦ g i) (by simp) * .of (g (n + 1)) :=
      Combinatorics.wordToList_injective (by
        rw [Combinatorics.wordToList_wordOfList, Combinatorics.wordToList_mul,
          Combinatorics.wordToList_wordOfList, Combinatorics.wordToList_of, List.ofFn_succ',
          List.concat_eq_append]
        rfl)
    rw [hsplit, map_mul, ih, evalSubstWord_of, prefixComp_succ]

private lemma exists_strictMono_mem_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, φ k ∈ S := by
  classical
  let φ : ℕ → ℕ := Nat.rec hS.nonempty.some fun _ prev ↦
    (hS.sdiff (Set.finite_Iic prev)).nonempty.some
  refine ⟨φ, strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_not_ge ((hS.sdiff (Set.finite_Iic (φ n))).nonempty.some_mem).2, fun k ↦ ?_⟩
  cases k with
  | zero => exact hS.nonempty.some_mem
  | succ n => exact ((hS.sdiff (Set.finite_Iic (φ n))).nonempty.some_mem).1

private lemma infForwardLimitSet_eq_univ (S : Subsemigroup (Substitution A)) :
    infForwardLimitSet S = infForwardLimitSetOf S univ := by
  rw [infForwardLimitSet_def, forwardLimitSet_def, ← infForwardLimitSetOf_def]

private lemma infForwardLimitSetOf_subset_infForwardLimitSet (S : Subsemigroup (Substitution A))
    (B : Set A) : infForwardLimitSetOf S B ⊆ infForwardLimitSet S := by
  rw [infForwardLimitSet_eq_univ]; intro x hx
  rw [mem_infForwardLimitSetOf_iff_mem_closure] at hx ⊢
  refine closure_mono (fun v hv ↦ ?_) hx
  rcases mem_letterOrbit.mp hv with ⟨s, hs, a, _, rfl⟩
  exact mem_letterOrbit.mpr ⟨s, hs, a, mem_univ a, rfl⟩

private lemma tendsto_length_prefixComp_atTop [Finite A] {F : Set (Substitution A)}
    (hFfin : F.Finite) (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F))
    {f : ℕ → Substitution A} (hf : ∀ n, f n ∈ Subsemigroup.closure F) {ψ : ℕ → ℕ}
    (hψ : Tendsto ψ atTop atTop) (a : ℕ → A) :
    Tendsto (fun k ↦ (prefixComp f (ψ k) (.of (a k))).length) atTop atTop := by
  choose v hv_eq using fun n ↦ mem_closure_iff_exists_evalSubstWord.mp (hf n)
  let vComp : ℕ → FreeSemigroup F := Nat.rec (v 0) fun n prev ↦ prev * v (n + 1)
  have hvComp_eval : ∀ n, evalSubstWord F (vComp n) = prefixComp f n := fun n ↦ by
    induction n with
    | zero => exact hv_eq 0
    | succ n ih =>
      change evalSubstWord F (vComp n * v (n + 1)) = prefixComp f n * f (n + 1)
      rw [map_mul, ih, hv_eq (n + 1)]
  have hvComp_len : ∀ n, n + 1 ≤ (vComp n).length := fun n ↦ by
    induction n with
    | zero => cases v 0; simp [vComp, FreeSemigroup.length]
    | succ n ih =>
      change n + 2 ≤ (vComp n * v (n + 1)).length
      rw [FreeSemigroup.length_mul]
      have hpos : 1 ≤ (v (n + 1)).length := by cases v (n + 1); simp [FreeSemigroup.length]
      omega
  have hw_len : Tendsto (fun k ↦ (vComp (ψ k)).length) atTop atTop :=
    tendsto_atTop.mpr fun M ↦ by
      filter_upwards [hψ.eventually_ge_atTop M] with k hk
      have := hvComp_len (ψ k); omega
  simpa only [hvComp_eval] using hflf.tendsto_length_evalSubstWord_atTop hFfin (a := a) hw_len

private lemma tendsto_length_word_of_tendsto_evalSubstWord [Finite A]
    {F : Set (Substitution A)} (hFfin : F.Finite) {u : ℕ → FreeSemigroup F} {a : A}
    (hlen : Tendsto (fun n ↦ (evalSubstWord F (u n) (.of a)).length) atTop atTop) :
    Tendsto (fun n ↦ (u n).length) atTop atTop := by
  have _ : Finite F := hFfin.to_subtype
  let Slen : Set ℕ := range fun p : F × A ↦ (p.1.1 (.of p.2)).length
  have hbdd : BddAbove Slen := (finite_range _).bddAbove
  let M : ℕ := sSup Slen + 2
  have hM_ge : ∀ (f : F) (b : A), (f.1 (.of b)).length ≤ M := fun f b ↦
    (le_csSup hbdd (mem_range_self (f, b))).trans (Nat.le_add_right _ 2)
  have hstep_word : ∀ (f : F) (z : FreeSemigroup A), (f.1 z).length ≤ z.length * M := fun f z ↦
    FreeSemigroup.recOnMul z (fun b ↦ by simpa using hM_ge f b) fun b z' _ ih ↦ by
      rw [map_mul, FreeSemigroup.length_mul, FreeSemigroup.length_mul, FreeSemigroup.length_of,
        Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (hM_ge f b) ih
  have hpow_bound : ∀ v : FreeSemigroup F, (evalSubstWord F v (.of a)).length ≤ M ^ v.length :=
    fun v ↦ FreeSemigroup.recOnMul v
      (fun f ↦ by simpa [evalSubstWord_of] using hM_ge f a)
      fun f v' _ ih ↦ by
        rw [map_mul, Combinatorics.Substitution.mul_apply, evalSubstWord_of,
          FreeSemigroup.length_mul, FreeSemigroup.length_of, Nat.add_comm, pow_succ]
        exact (hstep_word f _).trans (Nat.mul_le_mul_right M ih)
  refine tendsto_atTop.mpr fun L ↦ ?_
  filter_upwards [hlen.eventually_ge_atTop (M ^ L + 1)] with n hn
  by_contra hlt
  have hub := (hpow_bound (u n)).trans (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_ge hlt))
  omega

/-- Over a finite alphabet `A`, if `F` is a finite set of substitutions whose generated semigroup
`Subsemigroup.closure F` is fixed-letter-free, then the infinite-word forward limit set of
`Subsemigroup.closure F` coincides with `sAdicLimitSet F`. -/
theorem infForwardLimitSet_eq_sAdicLimitSet [Finite A] {F : Set (Substitution A)}
    (hFfin : F.Finite) (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F)) :
    infForwardLimitSet (Subsemigroup.closure F) = sAdicLimitSet F := by
  apply Subset.antisymm
  · intro x hx
    rw [infForwardLimitSet_eq_univ, mem_infForwardLimitSetOf_iff_exists_tendsto] at hx
    rcases hx with ⟨a, -, seq, hseq_mem, hseq_lim⟩
    choose u hu_eq using fun n ↦ mem_closure_iff_exists_evalSubstWord.mp (hseq_mem n)
    have himg_lim : Tendsto (fun n ↦ WordExt.finite (evalSubstWord F (u n) (.of a))) atTop
        (𝓝 (.infinite x)) := by simpa only [← hu_eq, Substitution.actExt_ofLetter] using hseq_lim
    have hu_len : Tendsto (fun n ↦ (u n).length) atTop atTop :=
      tendsto_length_word_of_tendsto_evalSubstWord hFfin
        (WordExt.tendsto_length_atTop_of_tendsto_infinite himg_lim)
    have _ : Finite F := hFfin.to_subtype
    obtain ⟨φ, fSub, w, hφ, hw_eq⟩ := exists_subseq_prefix_mul hu_len
    let pWord : ℕ → FreeSemigroup F := fun n ↦
      wordOfList (List.ofFn fun i : Fin (n + 1) ↦ fSub i) (by simp)
    let f : ℕ → Substitution A := fun n ↦ (fSub n).1
    let xSeq : ℕ → WordExt A := fun n ↦ (evalSubstWord F (w n)).actExt (.ofLetter a)
    let aSeq : ℕ → A := fun n ↦ (xSeq n).firstLetter
    have hp_eval : ∀ n, evalSubstWord F (pWord n) = prefixComp f n :=
      evalSubstWord_ofFn_eq_prefixComp fSub
    have hcomp_lim :
        Tendsto (fun n ↦ (prefixComp f n).actExt (xSeq n)) atTop (𝓝 (.infinite x)) := by
      refine (hseq_lim.comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun n ↦ ?_)
      dsimp only [Function.comp_def, xSeq]
      rw [← hu_eq (φ n), hw_eq n, map_mul, hp_eval n, Substitution.actExt_mul]
    have hp_len : Tendsto (fun n ↦ (pWord n).length) atTop atTop :=
      tendsto_atTop.mpr fun K ↦ eventually_atTop.mpr ⟨K, fun n hn ↦ by simp [pWord]; omega⟩
    have hlen_a :
        Tendsto (fun n ↦ (prefixComp f n (.of (xSeq n).firstLetter)).length) atTop atTop := by
      simpa only [hp_eval] using hflf.tendsto_length_evalSubstWord_atTop hFfin (a := aSeq) hp_len
    refine mem_sAdicLimitSet.mpr ⟨f, aSeq, fun n ↦ (fSub n).2, ?_⟩
    exact tendsto_actExt_of_firstLetter_eq (fun n ↦ by simp [aSeq]) hcomp_lim hlen_a
  · intro x hx
    rcases mem_sAdicLimitSet.mp hx with ⟨f, aSeq, hf, hlim⟩
    obtain ⟨a, ha_inf⟩ := Finite.exists_infinite_fiber aSeq
    obtain ⟨φ, hφ_mono, hφ_mem⟩ :=
      exists_strictMono_mem_of_infinite (Set.infinite_coe_iff.mp ha_inf)
    apply infForwardLimitSetOf_subset_infForwardLimitSet _ {a}
    rw [mem_infForwardLimitSetOf_singleton_iff_exists_tendsto]
    refine ⟨fun k ↦ prefixComp f (φ k),
      fun k ↦ prefixComp_mem (fun n ↦ Subsemigroup.subset_closure (hf n)) (φ k), ?_⟩
    exact (hlim.comp hφ_mono.tendsto_atTop).congr' (Eventually.of_forall fun k ↦ by
      dsimp only [Function.comp_def]; rw [mem_preimage.mp (hφ_mem k)])

/-- Extended-word formulation of `infForwardLimitSet_eq_sAdicLimitSet`: for finite `F` over a
finite alphabet `A` generating a fixed-letter-free semigroup, `forwardLimitSet` is the image of
`sAdicLimitSet F` under `WordExt.infinite`. -/
theorem forwardLimitSet_eq_image_sAdicLimitSet [Finite A] {F : Set (Substitution A)}
    (hFfin : F.Finite) (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F)) :
    forwardLimitSet (Subsemigroup.closure F) = WordExt.infinite '' sAdicLimitSet F := by
  rw [← infForwardLimitSet_eq_sAdicLimitSet hFfin hflf, infForwardLimitSet_eq_univ,
    forwardLimitSet_def, image_infinite_infForwardLimitSetOf]

/-- Over a finite alphabet `A`, if `F` is finite and `Subsemigroup.closure F` is fixed-letter-free,
then every `x ∈ infForwardLimitSet (Subsemigroup.closure F)` is represented by a single letter
`a : A` and a sequence `g` in `Subsemigroup.closure F` with
`(prefixComp g n).actExt (.ofLetter a) → .infinite x`. -/
theorem exists_letter_and_seq_tendsto_of_mem_infForwardLimitSet [Finite A]
    {F : Set (Substitution A)} (hFfin : F.Finite)
    (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F)) {x : ℕ → A}
    (hx : x ∈ infForwardLimitSet (Subsemigroup.closure F)) :
    ∃ (a : A) (g : ℕ → Substitution A),
      (∀ n, g n ∈ Subsemigroup.closure F) ∧
        Tendsto (fun n ↦ (prefixComp g n).actExt (.ofLetter a)) atTop (𝓝 (.infinite x)) := by
  have hsadic : x ∈ sAdicLimitSet F := by rwa [← infForwardLimitSet_eq_sAdicLimitSet hFfin hflf]
  rcases mem_sAdicLimitSet.mp hsadic with ⟨f, aSeq, hf, hlim⟩
  obtain ⟨a, ha_inf⟩ := Finite.exists_infinite_fiber aSeq
  obtain ⟨φ, hφ_mono, hφ_mem⟩ :=
    exists_strictMono_mem_of_infinite (Set.infinite_coe_iff.mp ha_inf)
  let g : ℕ → Substitution A := fun k ↦ match k with
    | 0 => prefixComp f (φ 0)
    | m + 1 => prefixComp (fun i ↦ f (φ m + 1 + i)) (φ (m + 1) - φ m - 1)
  have hf_mem : ∀ n, f n ∈ Subsemigroup.closure F := fun n ↦ Subsemigroup.subset_closure (hf n)
  have hg_mem : ∀ k, g k ∈ Subsemigroup.closure F := fun k ↦ by
    cases k with
    | zero => exact prefixComp_mem hf_mem (φ 0)
    | succ m => exact prefixComp_mem (fun i ↦ hf_mem _) _
  have hcomp_eq : ∀ k, prefixComp g k = prefixComp f (φ k) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ m ih =>
      have hlt : φ m < φ (m + 1) := hφ_mono (Nat.lt_succ_self m)
      have hadd : φ m + 1 + (φ (m + 1) - φ m - 1) = φ (m + 1) := by omega
      rw [prefixComp_succ, ih]
      exact (prefixComp_add_succ f (φ m) (φ (m + 1) - φ m - 1)).symm.trans (by rw [hadd])
  refine ⟨a, g, hg_mem, (hlim.comp hφ_mono.tendsto_atTop).congr' (Eventually.of_forall fun k ↦ ?_)⟩
  dsimp only [Function.comp_def]; rw [hcomp_eq k, mem_preimage.mp (hφ_mem k)]

end SAdicLimits

/-! ### 2. Fixed-Letter Counterexample (`fixedLetterExF`, `fixedLetterExG`) -/

section FixedLetterCounterexample

/-- First generator `f` (`false ↦ [false]`, `true ↦ [false, true]`) of the two-letter substitution
semigroup with fixed letter `false` separating the forward limit set from the s-adic limit set. -/
@[expose] def fixedLetterExF : Substitution Bool :=
  Substitution.ofLetterMap fun b ↦ if b then .of false * .of true else .of false
theorem fixedLetterExF_def :
    fixedLetterExF =
      Substitution.ofLetterMap fun b ↦ if b then .of false * .of true else .of false := rfl
@[simp, grind =] theorem fixedLetterExF_apply_of_false : fixedLetterExF (.of false) = .of false :=
  rfl
@[simp, grind =] theorem fixedLetterExF_apply_of_true :
    fixedLetterExF (.of true) = .of false * .of true := rfl

/-- Second generator `g` (`false ↦ [false]`, `true ↦ [true, true]`) of the two-letter substitution
semigroup with fixed letter `false` separating the forward limit set from the s-adic limit set. -/
@[expose] def fixedLetterExG : Substitution Bool :=
  Substitution.ofLetterMap fun b ↦ if b then .of true * .of true else .of false
theorem fixedLetterExG_def :
    fixedLetterExG =
      Substitution.ofLetterMap fun b ↦ if b then .of true * .of true else .of false := rfl
@[simp, grind =] theorem fixedLetterExG_apply_of_false : fixedLetterExG (.of false) = .of false :=
  rfl
@[simp, grind =] theorem fixedLetterExG_apply_of_true :
    fixedLetterExG (.of true) = .of true * .of true := rfl

private lemma fixedLetterExG_pow_apply_of_false (n : ℕ) :
    (fixedLetterExG ^ n) (.of false) = .of false := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Combinatorics.Substitution.mul_apply, ih, fixedLetterExG_apply_of_false]

private lemma wordToList_fixedLetterExG_pow_of_true (n : ℕ) :
    wordToList ((fixedLetterExG ^ n) (.of true)) = List.replicate (2 ^ n) true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Combinatorics.Substitution.mul_apply, fixedLetterExG_apply_of_true, map_mul]
    simp only [Combinatorics.wordToList_mul, ih, ← List.replicate_add, pow_succ', two_mul]

private lemma head_fixedLetterExG_pow_of_true (n : ℕ) :
    ((fixedLetterExG ^ n) (.of true)).head = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Combinatorics.Substitution.mul_apply, fixedLetterExG.head_apply, ih]; rfl

private lemma prefixComp_fixedLetterEx_of_false {f : ℕ → Substitution Bool}
    (hf : ∀ n, f n ∈ ({fixedLetterExF, fixedLetterExG} : Set (Substitution Bool))) (n : ℕ) :
    prefixComp f n (.of false) = .of false := by
  induction n with
  | zero =>
    rcases mem_insert_iff.mp (hf 0) with h | h
    · simp [h]
    · simp [mem_singleton_iff.mp h]
  | succ n ih =>
    rcases mem_insert_iff.mp (hf (n + 1)) with h | h
    · simp [h, ih]
    · simp [mem_singleton_iff.mp h, ih]

/-- Sharpness of the fixed-letter-free hypothesis: for the finite generating pair
`{fixedLetterExF, fixedLetterExG}`, the forward limit set strictly differs from the s-adic limit
set (witnessed by `false :: true :: true :: ...`). -/
theorem infForwardLimitSet_fixedLetterEx_ne_sAdicLimitSet :
    infForwardLimitSet (Subsemigroup.closure {fixedLetterExF, fixedLetterExG}) ≠
      sAdicLimitSet {fixedLetterExF, fixedLetterExG} := by
  let F : Set (Substitution Bool) := {fixedLetterExF, fixedLetterExG}
  let x : ℕ → Bool := PiNat.prependWord [false] fun _ ↦ true
  intro heq
  have hx_mem : x ∈ infForwardLimitSet (Subsemigroup.closure F) := by
    apply infForwardLimitSetOf_subset_infForwardLimitSet _ {true}
    rw [mem_infForwardLimitSetOf_singleton_iff_exists_tendsto]
    refine ⟨fun n ↦ fixedLetterExG ^ (n + 1) * fixedLetterExF, fun n ↦ mul_mem
      (pow_succ_mem (Subsemigroup.subset_closure (Or.inr rfl)) n)
      (Subsemigroup.subset_closure (Or.inl rfl)), ?_⟩
    rw [WordExt.tendsto_iff_forall_coord]; intro k
    have hlist : ∀ n : ℕ,
        wordToList ((fixedLetterExG ^ (n + 1) * fixedLetterExF) (.of true)) =
          false :: List.replicate (2 ^ (n + 1)) true := fun n ↦ by
      have hpow := wordToList_fixedLetterExG_pow_of_true (n + 1)
      simp only [Combinatorics.Substitution.mul_apply, fixedLetterExF_apply_of_true, map_mul,
        Combinatorics.wordToList_mul, fixedLetterExG_pow_apply_of_false,
        Combinatorics.wordToList_of, hpow, List.singleton_append]
    cases k with
    | zero =>
      refine Eventually.of_forall fun n ↦ ?_
      simp only [Substitution.actExt_ofLetter, Combinatorics.WordExt.coord_finite, hlist n,
        List.getElem?_cons_zero, Combinatorics.WordExt.coord_infinite]
      exact congrArg some (PiNat.prependWord_apply_of_lt (w := [false]) (n := 0) (by simp)).symm
    | succ j =>
      filter_upwards [eventually_ge_atTop j] with n hn
      have hlt : j < 2 ^ (n + 1) := lt_of_le_of_lt hn
        (lt_trans (Nat.lt_succ_self n) (Nat.lt_two_pow_self))
      simp only [Substitution.actExt_ofLetter, Combinatorics.WordExt.coord_finite, hlist n,
        List.getElem?_cons_succ, Combinatorics.WordExt.coord_infinite]
      rw [List.getElem?_eq_getElem (by simpa using hlt), List.getElem_replicate]
      exact congrArg some
        (PiNat.prependWord_apply_of_le (w := [false]) (x := fun _ ↦ true) (n := j + 1)
          (by simp)).symm
  rcases mem_sAdicLimitSet.mp (heq ▸ hx_mem) with ⟨f, aSeq, hf, hlim⟩
  have hlen_lim := WordExt.tendsto_length_atTop_of_tendsto_infinite
    (by simpa only [Substitution.actExt_ofLetter] using hlim)
  have ha_true : ∀ᶠ n in atTop, aSeq n = true := by
    filter_upwards [hlen_lim.eventually_ge_atTop 2] with n hn
    cases ha : aSeq n with
    | false =>
      rw [ha, prefixComp_fixedLetterEx_of_false hf n, FreeSemigroup.length_of] at hn; omega
    | true => rfl
  have hcoord := WordExt.tendsto_iff_forall_coord.mp hlim
  by_cases hex : ∃ m, f m = fixedLetterExF
  · rcases hex with ⟨m, hm⟩
    let M : Substitution Bool := prefixComp f m
    let L : ℕ := (M (.of true)).length
    have hM_false : M (.of false) = .of false := prefixComp_fixedLetterEx_of_false hf m
    have hM_first : ∀ c : Bool, M.firstLetter c = false := fun c ↦ by
      have hf_first : fixedLetterExF.firstLetter c = false := by
        cases c <;> simp [Combinatorics.Substitution.firstLetter_def]
      cases m with
      | zero => simp [M, hm, hf_first]
      | succ m' =>
        rw [show M = prefixComp f m' * f (m' + 1) from rfl, hm,
          Substitution.firstLetter_mul, hf_first]
        simp only [Combinatorics.Substitution.firstLetter_def,
          prefixComp_fixedLetterEx_of_false hf m']
        rfl
    have hL_ge : 2 ≤ L := by
      cases m with
      | zero => simp [L, M, hm, FreeSemigroup.length_mul]
      | succ m' =>
        change 2 ≤ ((prefixComp f m' * f (m' + 1)) (.of true)).length
        rw [hm, Combinatorics.Substitution.mul_apply, fixedLetterExF_apply_of_true]
        exact le_trans (by simp [FreeSemigroup.length_mul])
          ((prefixComp f m').length_le_length_apply _)
    obtain ⟨n, hn_ge, han, hc1, hcL⟩ :=
      ((eventually_ge_atTop (m + 1)).and (ha_true.and ((hcoord 1).and (hcoord L)))).exists
    obtain ⟨d, rfl⟩ : ∃ d, m + 1 + d = n := ⟨n - (m + 1), by omega⟩
    let R : Substitution Bool := prefixComp (fun i ↦ f (m + 1 + i)) d
    have hR_len : 2 ≤ (R (.of true)).length := by
      have hlast : 2 ≤ (f (m + 1 + d) (.of true)).length := by
        rcases mem_insert_iff.mp (hf (m + 1 + d)) with h | h
        · simp [h, FreeSemigroup.length_mul]
        · simp [mem_singleton_iff.mp h, FreeSemigroup.length_mul]
      cases d with
      | zero => simpa [R] using hlast
      | succ d' =>
        change 2 ≤ ((prefixComp (fun i ↦ f (m + 1 + i)) d' * f (m + 1 + (d' + 1)))
          (.of true)).length
        rw [Combinatorics.Substitution.mul_apply]
        exact hlast.trans ((prefixComp (fun i ↦ f (m + 1 + i)) d').length_le_length_apply _)
    obtain ⟨z, v, hz_len, huv⟩ :=
      Combinatorics.exists_eq_mul_of_lt_length (u := R (.of true)) zero_lt_one (by omega)
    have hz_eq : z = .of z.head := by
      cases z with
      | mk b t =>
        obtain rfl : t = [] :=
          List.eq_nil_of_length_eq_zero (by simpa [FreeSemigroup.length] using hz_len)
        rfl
    have hsplit : prefixComp f (m + 1 + d) (.of (aSeq (m + 1 + d))) = M (.of z.head) * M v := by
      rw [han, prefixComp_add_succ f m d, Combinatorics.Substitution.mul_apply,
        show prefixComp f m = M from rfl, show prefixComp (fun i ↦ f (m + 1 + i)) d = R from rfl,
        huv, map_mul]
      nth_rw 1 [hz_eq]
    have hidx_false :
        (wordToList (M (.of z.head) * M v))[(M (.of z.head)).length]? = some false := by
      simp only [Combinatorics.wordToList_mul]
      rw [List.getElem?_append_right (by simp), Combinatorics.length_wordToList, Nat.sub_self,
        Combinatorics.wordToList_def, List.getElem?_cons_zero, M.head_apply v, hM_first]
    cases hb : z.head with
    | false =>
      rw [hb, hM_false, FreeSemigroup.length_of] at hidx_false
      have hx1 : x 1 = true :=
        PiNat.prependWord_apply_of_le (w := [false]) (n := 1) (by simp)
      simp only [Substitution.actExt_ofLetter, Combinatorics.WordExt.coord_finite,
        Combinatorics.WordExt.coord_infinite] at hc1
      rw [hsplit, hb, hM_false, hx1] at hc1
      simp only [hidx_false] at hc1
      simp at hc1
    | true =>
      rw [hb] at hidx_false
      have hxL : x L = true :=
        PiNat.prependWord_apply_of_le (w := [false]) (n := L) (by simp; omega)
      simp only [Substitution.actExt_ofLetter, Combinatorics.WordExt.coord_finite,
        Combinatorics.WordExt.coord_infinite] at hcL
      dsimp only [L] at hcL
      rw [hsplit, hb, hxL] at hcL
      simp only [hidx_false] at hcL
      simp at hcL
  · push Not at hex
    have hfG : ∀ k, f k = fixedLetterExG := fun k ↦ by
      rcases hf k with h | h
      · exact (hex k h).elim
      · exact h
    have hpow : ∀ n, prefixComp f n = fixedLetterExG ^ (n + 1) := fun n ↦ by
      rw [funext hfG, prefixComp_const]
    obtain ⟨n, han, hc0⟩ := (ha_true.and (hcoord 0)).exists
    have hx0 : x 0 = false := PiNat.prependWord_apply_of_lt (w := [false]) (n := 0) (by simp)
    simp only [Substitution.actExt_ofLetter, han, hpow n, Combinatorics.WordExt.coord_finite,
      Combinatorics.wordToList_def, List.getElem?_cons_zero, head_fixedLetterExG_pow_of_true,
      Combinatorics.WordExt.coord_infinite, hx0] at hc0
    simp at hc0

end FixedLetterCounterexample

/-! ### 3. Fixed-Point Orbit Closure Characterizations (Sections 1 & 7) -/

section FixedPoints
variable {A : Type*}

/-- For a fixed-letter-free substitution semigroup `S`, no finite word is fixed by any element of
`S`, so `semigroupFixedPoints S = WordExt.infinite '' semigroupInfFixedPoints S`. -/
theorem IsFixedLetterFreeSemigroup.semigroupFixedPoints_eq_image
    {S : Subsemigroup (Substitution A)} (hflf : IsFixedLetterFreeSemigroup S) :
    semigroupFixedPoints S = WordExt.infinite '' semigroupInfFixedPoints S := by
  ext u; cases u with
  | finite w =>
    simp only [mem_semigroupFixedPoints, Combinatorics.Substitution.actExt_finite, mem_image,
      reduceCtorEq, and_false, exists_false, iff_false, not_exists, not_and]
    intro f hf hfw
    obtain ⟨a, ha⟩ :=
      f.exists_fixed_letter_iff_exists_fixed_word.mpr ⟨w, Combinatorics.WordExt.finite.inj hfw⟩
    exact Combinatorics.Substitution.isFixedLetterFree_iff.mp
      (isFixedLetterFreeSemigroup_iff.mp hflf f hf) a ha
  | infinite x => simp [Combinatorics.WordExt.infinite.injEq]

/-- Over a finite alphabet `A`, if `F` is finite, `Subsemigroup.closure F` is fixed-letter-free,
`f` is a sequence in `Subsemigroup.closure F`, and `(prefixComp f (φ k)).actExt (.ofLetter a)`
converges along a strictly monotone subsequence `φ` to `.infinite x` with `x 0 = a`, then
`.infinite x` lies in `closure (semigroupFixedPoints (Subsemigroup.closure F))`. -/
theorem mem_closure_semigroupFixedPoints_of_subseq_tendsto [Finite A]
    {F : Set (Substitution A)} (hFfin : F.Finite)
    (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F)) {a : A}
    {f : ℕ → Substitution A} (hf : ∀ n, f n ∈ Subsemigroup.closure F) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {x : ℕ → A} (hx0 : x 0 = a)
    (hlim : Tendsto (fun k ↦ (prefixComp f (φ k)).actExt (.ofLetter a)) atTop (𝓝 (.infinite x))) :
    WordExt.infinite x ∈ closure (semigroupFixedPoints (Subsemigroup.closure F)) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (WordExt.eventually_firstLetter_eq_of_tendsto hlim)
  let G : ℕ → Substitution A := fun j ↦ prefixComp f (φ (j + K))
  have hG_mem : ∀ j, G j ∈ Subsemigroup.closure F := fun j ↦ prefixComp_mem hf (φ (j + K))
  have hG_first : ∀ j, (G j).firstLetter a = a := fun j ↦ by
    simpa [G, hx0] using hK (j + K) (Nat.le_add_left K j)
  choose xSeq hxSeq0 hxSeqFix using fun j ↦
    ((G j).existsUnique_fixed_actInf
      (isFixedLetterFreeSemigroup_iff.mp hflf (G j) (hG_mem j)) (hG_first j)).exists
  have hG_lim : Tendsto (fun j ↦ (G j).actExt (.ofLetter a)) atTop (𝓝 (.infinite x)) :=
    (tendsto_add_atTop_iff_nat K).mpr hlim
  have hidx_top : Tendsto (fun j ↦ φ (j + K)) atTop atTop :=
    (tendsto_add_atTop_iff_nat K).mpr hφ.tendsto_atTop
  have hG_len :
      Tendsto (fun j ↦ (G j (.of (WordExt.ofLetter a).firstLetter)).length) atTop atTop :=
    tendsto_length_prefixComp_atTop hFfin hflf hf hidx_top fun _ ↦ a
  have hfix_lim : Tendsto (fun j ↦ WordExt.infinite (xSeq j)) atTop (𝓝 (.infinite x)) := by
    refine (tendsto_actExt_of_firstLetter_eq (ySeq := fun j ↦ .infinite (xSeq j))
      (fun j ↦ by simp [hxSeq0 j]) hG_lim hG_len).congr' (Eventually.of_forall fun j ↦ ?_)
    simp only [Combinatorics.Substitution.actExt_infinite, hxSeqFix j]
  refine mem_closure_of_tendsto hfix_lim (Eventually.of_forall fun j ↦ ?_)
  refine mem_semigroupFixedPoints.mpr ⟨G j, hG_mem j, ?_⟩
  simp only [Combinatorics.Substitution.actExt_infinite, hxSeqFix j]

/-- Infinite-word formulation of `mem_closure_semigroupFixedPoints_of_subseq_tendsto` over a
discrete finite alphabet `A`. -/
theorem mem_closure_semigroupInfFixedPoints_of_subseq_tendsto [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {F : Set (Substitution A)} (hFfin : F.Finite)
    (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F)) {a : A}
    {f : ℕ → Substitution A} (hf : ∀ n, f n ∈ Subsemigroup.closure F) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {x : ℕ → A} (hx0 : x 0 = a)
    (hlim : Tendsto (fun k ↦ (prefixComp f (φ k)).actExt (.ofLetter a)) atTop (𝓝 (.infinite x))) :
    x ∈ closure (semigroupInfFixedPoints (Subsemigroup.closure F)) := by
  rw [WordExt.isClosedEmbedding_infinite.isEmbedding.closure_eq_preimage_closure_image,
    ← hflf.semigroupFixedPoints_eq_image]
  exact mem_closure_semigroupFixedPoints_of_subseq_tendsto hFfin hflf hf hφ hx0 hlim

private lemma exists_repeated_coord_subseq_aux :
    ∀ (m : ℕ) (B : Type*) [Finite B], Nat.card B = m → ∀ {w : ℕ → FreeSemigroup B},
      StrictMono (fun n ↦ (w n).length) →
      ∃ (r : ℕ) (a : B) (nSeq lSeq : ℕ → ℕ),
        StrictMono nSeq ∧ StrictMono lSeq ∧ (∀ k, 0 < lSeq k) ∧
        ∀ k, r + lSeq k < (w (nSeq k)).length ∧
          (wordToList (w (nSeq k)))[r]? = some a ∧
          (wordToList (w (nSeq k)))[r + lSeq k]? = some a
  | 0, B, _, hcard, w, _ => by
    have _ : Nonempty B := ⟨(w 0).head⟩
    have hpos : 0 < Nat.card B := Nat.card_pos
    omega
  | m + 1, B, _, hcard, w, hw => by
    rcases eq_zero_or_pos m with rfl | hm_pos
    · obtain ⟨hsub, _⟩ := Nat.card_eq_one_iff_unique.mp hcard
      let a : B := (w 0).head
      have hlen_ge : ∀ k : ℕ, 2 ≤ (w (k + 1)).length := fun k ↦ by
        have h0 : 1 ≤ (w 0).length := by cases w 0; simp [FreeSemigroup.length]
        have hlt : (w 0).length < (w (k + 1)).length := hw (Nat.succ_pos k)
        omega
      refine ⟨0, a, fun k ↦ k + 1, fun k ↦ (w (k + 1)).length - 1,
        fun _ _ h ↦ Nat.add_lt_add_right h 1,
        fun i j hij ↦ ?_,
        fun k ↦ by dsimp only; have := hlen_ge k; omega,
        fun k ↦ ?_⟩
      · dsimp only
        have h1 := hlen_ge i
        have hlt : (w (i + 1)).length < (w (j + 1)).length := hw (Nat.add_lt_add_right hij 1)
        omega
      · dsimp only
        have hk := hlen_ge k
        refine ⟨by omega, ?_, ?_⟩
        · rw [List.getElem?_eq_getElem (by rw [Combinatorics.length_wordToList]; omega)]
          exact congrArg some (hsub.elim _ a)
        · rw [List.getElem?_eq_getElem (by rw [Combinatorics.length_wordToList]; omega)]
          exact congrArg some (hsub.elim _ a)
    · classical
      obtain ⟨e, he_inf⟩ := Finite.exists_infinite_fiber fun n : ℕ ↦ (w n).head
      let E : Set ℕ := (fun n : ℕ ↦ (w n).head) ⁻¹' {e}
      have hE : E.Infinite := Set.infinite_coe_iff.mp he_inf
      by_cases hrep : ∀ M : ℕ, ∃ n ∈ E, ∃ l : ℕ,
          M < l ∧ l < (w n).length ∧ (wordToList (w n))[l]? = some e
      · choose nOf hnE lOf hM_lt hl_len hl_eq using hrep
        let step : ℕ × ℕ → ℕ × ℕ := fun p ↦
          let M := max p.2 (w p.1).length
          (nOf M, lOf M)
        let nl : ℕ → ℕ × ℕ := Nat.rec (nOf 0, lOf 0) fun _ prev ↦ step prev
        have hnl_mem : ∀ k, (nl k).1 ∈ E := fun k ↦ by
          cases k with | zero => exact hnE 0 | succ _ => exact hnE _
        have hnl_pos : ∀ k, 0 < (nl k).2 := fun k ↦ by
          cases k with
          | zero => exact hM_lt 0
          | succ _ => exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hM_lt _)
        have hnl_lt_len : ∀ k, (nl k).2 < (w (nl k).1).length := fun k ↦ by
          cases k with | zero => exact hl_len 0 | succ _ => exact hl_len _
        have hnl_coord : ∀ k, (wordToList (w (nl k).1))[(nl k).2]? = some e := fun k ↦ by
          cases k with | zero => exact hl_eq 0 | succ _ => exact hl_eq _
        have hn_mono : StrictMono fun k ↦ (nl k).1 :=
          strictMono_nat_of_lt_succ fun k ↦ by
            let M := max (nl k).2 (w (nl k).1).length
            have hlen_lt : (w (nl k).1).length < (w (nl (k + 1)).1).length :=
              lt_trans (lt_of_le_of_lt (le_max_right _ _) (hM_lt M)) (hl_len M)
            by_contra hge
            exact not_le_of_gt hlen_lt (hw.monotone (Nat.le_of_not_lt hge))
        have hl_mono : StrictMono fun k ↦ (nl k).2 :=
          strictMono_nat_of_lt_succ fun k ↦ lt_of_le_of_lt (le_max_left _ _) (hM_lt _)
        refine ⟨0, e, fun k ↦ (nl k).1, fun k ↦ (nl k).2, hn_mono, hl_mono, hnl_pos, fun k ↦ ?_⟩
        refine ⟨by simpa using hnl_lt_len k, ?_, by simpa using hnl_coord k⟩
        simp only [Combinatorics.wordToList_def, List.getElem?_cons_zero]
        exact congrArg some (mem_preimage.mp (hnl_mem k))
      · push Not at hrep
        rcases hrep with ⟨M, hM⟩
        let s : ℕ := M + 1
        obtain ⟨p, hp_mono, hp_mem⟩ :=
          exists_strictMono_mem_of_infinite (hE.sdiff (Set.finite_Iic s))
        have hp_len : ∀ n : ℕ, s < (w (p n)).length := fun n ↦
          lt_of_lt_of_le (Nat.lt_of_not_ge (hp_mem n).2) (hw.id_le (p n))
        let B' := {b : B // b ≠ e}
        have hcard' : Nat.card B' = m := by
          change Nat.card {b : B // ¬ b = e} = m
          have hsum := Nat.card_congr (Equiv.sumCompl (fun b : B ↦ b = e))
          rw [Nat.card_sum] at hsum
          have he1 : Nat.card {b : B // b = e} = 1 := Nat.card_unique
          omega
        have hdrop_ne_e : ∀ (n : ℕ) (b : B), b ∈ (wordToList (w (p n))).drop s → b ≠ e := by
          intro n b hb hbe; subst hbe
          obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hb
          have hlen_drop : ((wordToList (w (p n))).drop s).length = (w (p n)).length - s := by
            simp
          rw [List.getElem_drop] at hget
          have hidx_lt : s + i < (w (p n)).length := by omega
          have hsome : (wordToList (w (p n)))[s + i]? = some b := by
            rw [List.getElem?_eq_getElem (by rwa [Combinatorics.length_wordToList]), hget]
          exact hM (p n) (hp_mem n).1 (s + i) (by omega) hidx_lt hsome
        have hpmap_ne_nil : ∀ n : ℕ,
            ((wordToList (w (p n))).drop s).pmap Subtype.mk (hdrop_ne_e n) ≠ [] := by
          intro n hnil
          have hlen := congrArg List.length hnil
          simp only [List.length_pmap, List.length_drop, Combinatorics.length_wordToList,
            List.length_nil] at hlen
          have := hp_len n; omega
        let v : ℕ → FreeSemigroup B' := fun n ↦
          wordOfList (((wordToList (w (p n))).drop s).pmap Subtype.mk (hdrop_ne_e n))
            (hpmap_ne_nil n)
        have hv_len : ∀ n : ℕ, (v n).length = (w (p n)).length - s := fun n ↦ by simp [v]
        have hv_mono : StrictMono fun n ↦ (v n).length := fun i j hij ↦ by
          dsimp only; rw [hv_len i, hv_len j]
          have hlt : (w (p i)).length < (w (p j)).length := hw (hp_mono hij)
          have hsi := hp_len i; omega
        obtain ⟨r', a', nSeq, lSeq, hnSeq, hlSeq, hlPos, hprop⟩ :=
          exists_repeated_coord_subseq_aux m B' hcard' hv_mono
        refine ⟨s + r', a'.1, fun k ↦ p (nSeq k), lSeq, hp_mono.comp hnSeq, hlSeq, hlPos,
          fun k ↦ ?_⟩
        dsimp only
        obtain ⟨hlt_v, hc1, hc2⟩ := hprop k
        rw [hv_len] at hlt_v
        have hsi := hp_len (nSeq k)
        have hmap_list : (wordToList (v (nSeq k))).map Subtype.val =
            (wordToList (w (p (nSeq k)))).drop s := by simp [v, List.map_pmap, List.pmap_eq_map]
        have hcoord_transfer : ∀ idx : ℕ, (wordToList (v (nSeq k)))[idx]? = some a' →
            (wordToList (w (p (nSeq k))))[s + idx]? = some a'.1 := fun idx hidx ↦ by
          have h1 := congrArg (Option.map Subtype.val) hidx
          rwa [← List.getElem?_map, hmap_list, List.getElem?_drop] at h1
        exact ⟨by omega, hcoord_transfer r' hc1,
          by simpa [Nat.add_assoc] using hcoord_transfer (r' + lSeq k) hc2⟩

/-- Over a finite alphabet `A`, for any sequence `w : ℕ → FreeSemigroup A` with strictly increasing
word lengths, there exist a coordinate `r : ℕ`, a letter `a : A`, and strictly increasing index and
shift sequences `nSeq, lSeq : ℕ → ℕ` with `0 < lSeq k` such that every `w (nSeq k)` has `a` at both
coordinates `r` and `r + lSeq k`. -/
theorem exists_repeated_coord_subseq [Finite A] {w : ℕ → FreeSemigroup A}
    (hw : StrictMono fun n ↦ (w n).length) :
    ∃ (r : ℕ) (a : A) (nSeq lSeq : ℕ → ℕ),
      StrictMono nSeq ∧ StrictMono lSeq ∧ (∀ k, 0 < lSeq k) ∧
      ∀ k, r + lSeq k < (w (nSeq k)).length ∧
        (wordToList (w (nSeq k)))[r]? = some a ∧
        (wordToList (w (nSeq k)))[r + lSeq k]? = some a :=
  exists_repeated_coord_subseq_aux (Nat.card A) A rfl hw

/-- Over a finite alphabet `A`, the forward limit set of a finitely generated fixed-letter-free
substitution semigroup `S = Subsemigroup.closure F` equals the closure of the `S`-orbit of
`semigroupFixedPoints S`. -/
theorem forwardLimitSet_eq_closure_semigroupOrbit_fixedPoints [Finite A]
    {F : Set (Substitution A)} (hFfin : F.Finite)
    (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F)) :
    forwardLimitSet (Subsemigroup.closure F) =
      closure (semigroupOrbit (Subsemigroup.closure F)
        (semigroupFixedPoints (Subsemigroup.closure F))) := by
  let S := Subsemigroup.closure F
  let X := semigroupFixedPoints S
  apply Subset.antisymm
  · intro u hu
    rcases forwardLimitSetOf_subset_range_infinite S univ
      (by rwa [← forwardLimitSet_def]) with ⟨x, rfl⟩
    have hx : x ∈ infForwardLimitSet S := infinite_mem_forwardLimitSet.mp hu
    obtain ⟨b, g, hg_mem, hg_lim⟩ :=
      exists_letter_and_seq_tendsto_of_mem_infForwardLimitSet hFfin hflf hx
    let G : ℕ → ℕ → Substitution A := fun m d ↦ prefixComp (fun i ↦ g (m + i)) d
    let w : ℕ → FreeSemigroup A := fun n ↦
      wordOfList (List.ofFn fun j : Fin (n + 1) ↦ (G j.1 (n - j.1)).firstLetter b) (by simp)
    have hw_len : ∀ n, (w n).length = n + 1 := fun n ↦ by
      rw [← Combinatorics.length_wordToList]
      dsimp only [w]
      rw [Combinatorics.wordToList_wordOfList, List.length_ofFn]
    have hw_mono : StrictMono fun n ↦ (w n).length := fun _ _ h ↦ by
      dsimp only; rw [hw_len, hw_len]; exact Nat.add_lt_add_right h 1
    obtain ⟨r, a, nSeq, lSeq, hnSeq, hlSeq, hlPos, hrep⟩ := exists_repeated_coord_subseq hw_mono
    have hr_lt : ∀ k, r + lSeq k ≤ nSeq k := fun k ↦ by
      have h := (hrep k).1; rw [hw_len] at h; omega
    have hcoord_G : ∀ {n idx : ℕ} (hidx : idx < n + 1),
        (wordToList (w n))[idx]? = some ((G idx (n - idx)).firstLetter b) := fun {n idx} hidx ↦ by
      dsimp only [w]
      simp only [Combinatorics.wordToList_wordOfList]
      rw [List.getElem?_eq_getElem (by simpa using hidx), List.getElem_ofFn]
    have ha_r : ∀ k, (G r (nSeq k - r)).firstLetter b = a := fun k ↦ by
      have h := (hrep k).2.1
      rw [hcoord_G (by have := hr_lt k; omega)] at h; exact Option.some.inj h
    have ha_rl : ∀ k, (G (r + lSeq k) (nSeq k - (r + lSeq k))).firstLetter b = a := fun k ↦ by
      have h := (hrep k).2.2
      rw [hcoord_G (by have := hr_lt k; omega)] at h; exact Option.some.inj h
    let h : ℕ → Substitution A := fun i ↦ g (r + i)
    have hh_mem : ∀ i, h i ∈ S := fun i ↦ hg_mem (r + i)
    let dSeq : ℕ → ℕ := fun k ↦ lSeq k - 1
    have hd_mono : StrictMono dSeq := fun i j hij ↦ by
      have hi := hlPos i; have hlt := hlSeq hij; dsimp [dSeq]; omega
    have hsplit_G : ∀ k,
        prefixComp h (dSeq k) * G (r + lSeq k) (nSeq k - (r + lSeq k)) = G r (nSeq k - r) :=
      fun k ↦ by
        have hpos := hlPos k; have hle := hr_lt k
        have hadd : dSeq k + 1 + (nSeq k - (r + lSeq k)) = nSeq k - r := by
          dsimp only [dSeq]; omega
        have hc := prefixComp_add_succ h (dSeq k) (nSeq k - (r + lSeq k))
        rw [hadd] at hc
        have hfun : (fun i ↦ g (r + lSeq k + i)) = fun i ↦ h (dSeq k + 1 + i) := by
          funext i; dsimp [h, dSeq]; congr 1; omega
        dsimp only [G]; rw [hfun]; exact hc.symm
    have hH_first : ∀ k, (prefixComp h (dSeq k)).firstLetter a = a := fun k ↦
      calc (prefixComp h (dSeq k)).firstLetter a
          = (prefixComp h (dSeq k)).firstLetter
              ((G (r + lSeq k) (nSeq k - (r + lSeq k))).firstLetter b) := by rw [ha_rl k]
        _ = (G r (nSeq k - r)).firstLetter b := by
              rw [← Substitution.firstLetter_mul, hsplit_G k]
        _ = a := ha_r k
    obtain ⟨v, -, ψ, hψ_mono, hψ_lim⟩ := isCompact_univ.isSeqCompact
      (x := fun k ↦ (prefixComp h (dSeq k)).actExt (.ofLetter a)) fun _ ↦ mem_univ _
    have hlen_H : Tendsto (fun k ↦ (prefixComp h (dSeq (ψ k)) (.of a)).length) atTop atTop :=
      tendsto_length_prefixComp_atTop hFfin hflf hh_mem (hd_mono.comp hψ_mono).tendsto_atTop
        fun _ ↦ a
    cases v with
    | finite z =>
      exfalso
      have hev := hψ_lim.eventually ((WordExt.isOpen_singleton_finite z).mem_nhds rfl)
      obtain ⟨K, heq, hge⟩ := (hev.and (hlen_H.eventually_ge_atTop (z.length + 1))).exists
      simp only [Function.comp_def, Substitution.actExt_ofLetter,
        Combinatorics.WordExt.finite.injEq] at heq
      have := congrArg FreeSemigroup.length heq; omega
    | infinite y =>
      have hy0 : y 0 = a := by
        obtain ⟨K, hK⟩ := (WordExt.eventually_firstLetter_eq_of_tendsto hψ_lim).exists
        simpa [Function.comp_def, hH_first (ψ K)] using hK.symm
      have hy_cl : WordExt.infinite y ∈ closure X :=
        mem_closure_semigroupFixedPoints_of_subseq_tendsto hFfin hflf hh_mem
          (hd_mono.comp hψ_mono) hy0 hψ_lim
      have hGr_lim : Tendsto (fun k ↦ (G r (nSeq (ψ k) - r)).actExt (.ofLetter b))
          atTop (𝓝 (.infinite y)) := by
        have htrans := tendsto_actExt_of_firstLetter_eq
          (xSeq := fun _ ↦ .ofLetter a)
          (ySeq := fun k ↦
            (G (r + lSeq (ψ k)) (nSeq (ψ k) - (r + lSeq (ψ k)))).actExt (.ofLetter b))
          (F := fun k ↦ prefixComp h (dSeq (ψ k)))
          (fun k ↦ by simp [ha_rl (ψ k)]) hψ_lim (by simpa using hlen_H)
        refine htrans.congr' (Eventually.of_forall fun k ↦ ?_)
        rw [← Substitution.actExt_mul, hsplit_G (ψ k)]
      have hg_sub_lim : Tendsto (fun k ↦ (prefixComp g (nSeq (ψ k))).actExt (.ofLetter b))
          atTop (𝓝 (.infinite x)) := hg_lim.comp (hnSeq.comp hψ_mono).tendsto_atTop
      cases r with
      | zero =>
        have hG0 : ∀ k, G 0 (nSeq (ψ k) - 0) = prefixComp g (nSeq (ψ k)) := fun k ↦ by simp [G]
        rw [tendsto_nhds_unique hg_sub_lim (by simpa only [hG0] using hGr_lim)]
        refine closure_mono (fun q hq ↦ ?_) hy_cl
        rcases mem_semigroupFixedPoints.mp hq with ⟨s, hs, hsq⟩
        exact mem_semigroupOrbit.mpr ⟨s, hs, q, hq, hsq⟩
      | succ r' =>
        let g₀ : Substitution A := prefixComp g r'
        have hg₀_mem : g₀ ∈ S := prefixComp_mem hg_mem r'
        have hmul_g₀ : ∀ k,
            prefixComp g (nSeq (ψ k)) = g₀ * G (r' + 1) (nSeq (ψ k) - (r' + 1)) := fun k ↦ by
          have hle := hr_lt (ψ k); have hpos := hlPos (ψ k)
          have hadd : r' + 1 + (nSeq (ψ k) - (r' + 1)) = nSeq (ψ k) := by omega
          simpa [g₀, G, hadd] using prefixComp_add_succ g r' (nSeq (ψ k) - (r' + 1))
        have hg₀_lim : Tendsto (fun k ↦ (prefixComp g (nSeq (ψ k))).actExt (.ofLetter b))
            atTop (𝓝 (g₀.actExt (.infinite y))) := by
          refine ((g₀.continuous_actExt.tendsto (.infinite y)).comp hGr_lim).congr'
            (Eventually.of_forall fun k ↦ ?_)
          dsimp only [Function.comp_def]; rw [← Substitution.actExt_mul, ← hmul_g₀ k]
        rw [tendsto_nhds_unique hg_sub_lim hg₀_lim]
        refine closure_mono ?_
          (image_closure_subset_closure_image g₀.continuous_actExt (mem_image_of_mem _ hy_cl))
        rintro _ ⟨q, hq, rfl⟩; exact mem_semigroupOrbit.mpr ⟨g₀, hg₀_mem, q, hq, rfl⟩
  · rw [forwardLimitSet_def]
    refine (isClosed_forwardLimitSetOf S univ).closure_subset_iff.mpr ?_
    rintro v ⟨s, hs, u, hu, rfl⟩
    refine actExt_mem_forwardLimitSetOf hs ?_
    rw [← forwardLimitSet_def]
    rw [hflf.semigroupFixedPoints_eq_image] at hu
    rcases hu with ⟨z, hz, rfl⟩
    rcases mem_semigroupInfFixedPoints.mp hz with ⟨f, hfS, hfz⟩
    have hpow := f.tendsto_pow_ofLetter_fixedPoint
      (isFixedLetterFreeSemigroup_iff.mp hflf f hfS) rfl hfz
    rw [infinite_mem_forwardLimitSet]
    apply infForwardLimitSetOf_subset_infForwardLimitSet S {z 0}
    exact mem_infForwardLimitSetOf_singleton_iff_exists_tendsto.mpr
      ⟨fun n ↦ f ^ (n + 1), pow_succ_mem hfS, (tendsto_add_atTop_iff_nat 1).mpr hpow⟩

/-- Infinite-word formulation of `forwardLimitSet_eq_closure_semigroupOrbit_fixedPoints` over a
discrete finite alphabet `A`. -/
theorem infForwardLimitSet_eq_closure_semigroupInfOrbit_fixedPoints [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {F : Set (Substitution A)} (hFfin : F.Finite)
    (hflf : IsFixedLetterFreeSemigroup (Subsemigroup.closure F)) :
    infForwardLimitSet (Subsemigroup.closure F) =
      closure (semigroupInfOrbit (Subsemigroup.closure F)
        (semigroupInfFixedPoints (Subsemigroup.closure F))) := by
  let S := Subsemigroup.closure F
  have himg : WordExt.infinite '' semigroupInfOrbit S (semigroupInfFixedPoints S) =
      semigroupOrbit S (semigroupFixedPoints S) := by
    ext v; rw [hflf.semigroupFixedPoints_eq_image]; constructor
    · rintro ⟨y, ⟨s, hs, x, hx, rfl⟩, rfl⟩
      exact mem_semigroupOrbit.mpr ⟨s, hs, .infinite x, mem_image_of_mem _ hx, rfl⟩
    · rintro ⟨s, hs, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨s.actInf x, mem_semigroupInfOrbit.mpr ⟨s, hs, x, hx, rfl⟩, rfl⟩
  rw [WordExt.isClosedEmbedding_infinite.isEmbedding.closure_eq_preimage_closure_image, himg,
    ← forwardLimitSet_eq_closure_semigroupOrbit_fixedPoints hFfin hflf, infForwardLimitSet_def]

end FixedPoints

end Papers.arxiv_2305_00078
