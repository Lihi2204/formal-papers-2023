module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Hamaker, "Dual Schubert polynomials
   via a Cauchy identity", arXiv:2311.18099, https://arxiv.org/abs/2311.18099. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18099.NilCoxeter

/-!
# Reduced Compatible Sequences, Billey–Jockusch–Stanley Formula, and Bounded Biwords

This module formalizes reduced compatible sequences `RCSeq`, the Billey–Jockusch–Stanley
expansion (`bjs_formula`, `\label{eq:bjs}` via `schubertPoly_eq_sum_ncList_sublists`), the
Case-1 Erratum 2 counterexample (`bjs_lt_counterexample`, `DualSchubNote.tex:265`), the fiber
Monk bijection (`fiberMonkBijection`), and `BoundedBiword` (`DualSchubNote.tex:277–284, 343`).

## Main declarations

* `RCSeq`, `RCSeq.weight`, `bjsPoly`, `coeff_bjsPoly`, `bjs_formula`.
* `RCSeqLt`, `bjsPolyLt`, `bjs_lt_counterexample`.
* `MonkBijection`, `fiberMonkBijection`, `BoundedBiword`.

## Source correspondence

* `DualSchubNote.tex` (`arXiv:2311.18099`):
  * Section 2.2 (`\label{eq:bjs}`, `RC(w)`, Monk bijections)
  * Section 3 (bounded biwords `\label{def:bb}`)

## Formalization Notes

* `DualSchubNote.tex:265`: the source writes the compatibility condition for `i_k = i_{k+1}` as
  `a_k < a_{k+1}` instead of `a_{k+1} < a_k`. `bjs_lt_counterexample` proves that the reversed
  inequality fails already at $s_1 s_0$ and $s_0 s_1$, while `RCSeq` and `bjs_formula` use the
  standard decreasing condition `a_{k+1} < a_k`.
-/

public section

namespace Papers.arxiv_2311_18099

open Combinatorics.DoubleSchubert

section RCSeqAndBJS

/-- A reduced compatible sequence for `w : SymmInf` (correct Billey–Jockusch–Stanley
convention: `i_k = i_{k+1}` implies `a_{k+1} < a_k`). -/
@[ext] structure RCSeq (w : SymmInf) where
  /-- The underlying reduced word $(a_0, \dots, a_{p-1})$ for `w`. -/
  word : List ℕ
  /-- The compatible sequence $(i_0, \dots, i_{p-1})$. -/
  compat : List ℕ
  /-- Proof that `word` is a reduced word for `w`. -/
  isReduced : IsReducedWord w word
  /-- Equal lengths `compat.length = word.length`. -/
  length_eq : compat.length = word.length
  /-- Weak monotonicity $i_k \le i_{k+1}$. -/
  mono : ∀ k (hk : k + 1 < compat.length), compat[k] ≤ compat[k + 1]
  /-- Upper bound $i_k \le a_k$. -/
  le_word : ∀ k (hk : k < compat.length) (hkw : k < word.length), compat[k] ≤ word[k]
  /-- Strict descent $i_k = i_{k+1} \implies a_{k+1} < a_k$. -/
  strict_descent : ∀ k (hk : k + 1 < compat.length) (hkw : k + 1 < word.length),
    compat[k] = compat[k + 1] → word[k + 1] < word[k]

/-- Finiteness of candidate `(word, compat)` pairs for `RCSeq w` and `RCSeqLt w`. -/
theorem finite_pair_of_bounded (w : SymmInf) :
    {p : List ℕ × List ℕ | IsReducedWord w p.1 ∧ p.2.length = p.1.length ∧
      ∀ k (hk : k < p.2.length) (hkw : k < p.1.length), p.2[k] ≤ p.1[k]}.Finite := by
  obtain ⟨n, hw⟩ := exists_mem_symmSubgroup w
  refine ((finite_lists_of_bounded n (coxeterLength w)).prod
    (finite_lists_of_bounded n (coxeterLength w))).subset ?_
  rintro ⟨a, b⟩ ⟨ha, hlen, hle⟩
  have hlt : ∀ r ∈ a, r < n := fun r hr ↦
    Nat.lt_of_succ_lt (mem_of_isReducedWord_of_mem_symmSubgroup hw ha hr)
  refine ⟨⟨ha.2, hlt⟩, ⟨hlen.trans ha.2, fun r hr ↦ ?_⟩⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
  exact lt_of_le_of_lt (hle k hk (hlen ▸ hk)) (hlt _ (List.getElem_mem (hlen ▸ hk)))

/-- Finiteness of `RCSeq w` for every `w : SymmInf`. -/
theorem finite_rcSeq (w : SymmInf) : Finite (RCSeq w) :=
  @Finite.of_injective _ _ (finite_pair_of_bounded w).to_subtype
    (fun r : RCSeq w ↦ ⟨(r.word, r.compat), r.isReduced, r.length_eq, r.le_word⟩) fun _ _ h ↦
      RCSeq.ext (congrArg (Prod.fst ∘ Subtype.val) h) (congrArg (Prod.snd ∘ Subtype.val) h)

/-- Fintype instance for `RCSeq w`. -/
noncomputable instance instFintypeRCSeq (w : SymmInf) : Fintype (RCSeq w) :=
  @Fintype.ofFinite (RCSeq w) (finite_rcSeq w)

/-- The exponent weight vector $\alpha(r) : \mathbb{N}_0 \to_0 \mathbb{N}_0$ of `r : RCSeq w`. -/
noncomputable def RCSeq.weight {w : SymmInf} (r : RCSeq w) : ℕ →₀ ℕ :=
  r.compat.foldr (fun i f ↦ f + Finsupp.single i 1) 0

/-- Definitional unfolding of `RCSeq.weight`. -/
lemma RCSeq.weight_def {w : SymmInf} (r : RCSeq w) :
    r.weight = r.compat.foldr (fun i f ↦ f + Finsupp.single i 1) 0 := (rfl)

@[simp] theorem RCSeq.weight_apply {w : SymmInf} (r : RCSeq w) (i : ℕ) :
    r.weight i = r.compat.count i := by
  rw [RCSeq.weight_def]
  induction r.compat <;> simp [Finsupp.single_apply, List.count_cons, beq_iff_eq, *]

/-- Monomial identity $\prod_k x_{i_k} = x^{\mathrm{weight}(r)}$ for `r : RCSeq w`. -/
theorem RCSeq.prod_X_eq_monomial (R : Type*) [CommRing R] {w : SymmInf} (r : RCSeq w) :
    (r.compat.map (MvPolynomial.X : ℕ → MvPolynomial ℕ R)).prod =
      MvPolynomial.monomial r.weight 1 := by
  rw [RCSeq.weight_def]; induction r.compat with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, List.foldr_cons, ih]
    rw [← pow_one (MvPolynomial.X a : MvPolynomial ℕ R), MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, add_comm]

/-- The Billey–Jockusch–Stanley polynomial $\sum_{r \in \mathrm{RC}(w)} x^{\mathrm{weight}(r)}$.
-/
noncomputable def bjsPoly (R : Type*) [CommRing R] (w : SymmInf) : MvPolynomial ℕ R :=
  ∑ r : RCSeq w, (r.compat.map MvPolynomial.X).prod

/-- Definitional unfolding of `bjsPoly`. -/
lemma bjsPoly_def (R : Type*) [CommRing R] (w : SymmInf) :
    bjsPoly R w = ∑ r : RCSeq w, (r.compat.map MvPolynomial.X).prod := (rfl)

/-- Coefficient of $x^\alpha$ in `bjsPoly R w` counts reduced compatible sequences of weight
$\alpha$. -/
theorem coeff_bjsPoly (R : Type*) [CommRing R] (w : SymmInf) (α : ℕ →₀ ℕ) :
    (bjsPoly R w).coeff α = (Fintype.card {r : RCSeq w // r.weight = α} : R) := by
  classical
  rw [bjsPoly_def, MvPolynomial.coeff_sum]
  simp_rw [RCSeq.prod_X_eq_monomial, MvPolynomial.coeff_monomial, Finset.sum_boole,
    ← Fintype.card_subtype]

private lemma rcSeq_zip_mem_sublists {N : ℕ} {w : SymmInf} (hw : w ∈ symmSubgroup (N + 1))
    (r : RCSeq w) : r.compat.zip r.word ∈ (ncList N).sublists := by
  rw [List.mem_sublists]; have hlen := r.length_eq
  have hadj : ∀ k (hk : k + 1 < r.compat.length),
      ncRel (r.compat[k]'(by omega), r.word[k]'(by omega))
        (r.compat[k + 1], r.word[k + 1]'(by omega)) := fun k hk ↦
    (lt_or_eq_of_le (r.mono k hk)).elim Or.inl
      fun h ↦ Or.inr ⟨h, r.strict_descent k hk (by omega) h⟩
  have hstep : ∀ i j (hij : i < j) (hj : j < r.compat.length),
      ncRel (r.compat[i]'(by omega), r.word[i]'(by omega))
        (r.compat[j], r.word[j]'(hlen ▸ hj)) := by
    intro i j; induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro hij hj
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
      · exact hadj i hj
      · exact ncRel_trans (ih hlt (by omega)) (hadj j hj)
  refine sublist_of_pairwise (R := ncRel) (fun p ↦ by rw [ncRel_def]; simp) ncRel_trans
    (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
      simp only [List.getElem_zip]; exact hstep i j hij (by simpa [hlen] using hj))
    (ncList_pairwise N) fun p hp ↦ ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
  have hkc : k < r.compat.length := by simpa [hlen] using hk
  have hkw : k < r.word.length := hlen ▸ hkc
  rw [List.getElem_zip, mem_ncList_iff]
  exact ⟨r.le_word k hkc hkw, Nat.lt_of_succ_lt_succ
    (mem_of_isReducedWord_of_mem_symmSubgroup hw r.isReduced (List.getElem_mem hkw))⟩

private noncomputable def rcSeqEquivSublist {N : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup (N + 1)) :
    RCSeq w ≃ {s : List (ℕ × ℕ) // s ∈ (ncList N).sublists ∧ IsReducedWord w (s.map Prod.snd)}
    where
  toFun r := ⟨r.compat.zip r.word, rcSeq_zip_mem_sublists hw r, by
    simpa [List.map_snd_zip (le_of_eq r.length_eq.symm)] using r.isReduced⟩
  invFun s :=
    have hsub := List.mem_sublists.mp s.2.1; have hp := (ncList_pairwise N).sublist hsub
    { word := s.1.map Prod.snd, compat := s.1.map Prod.fst, isReduced := s.2.2
      length_eq := by simp
      mono := fun k hk ↦ by
        rcases (List.pairwise_iff_getElem.mp hp) k (k + 1) (by simp at hk; omega)
          (by simpa using hk) (by omega) with h | ⟨h, _⟩ <;> simp <;> omega
      le_word := fun k hk _ ↦ by
        have hks : k < s.1.length := by simpa using hk
        simpa using (mem_ncList_iff.mp (hsub.subset (List.getElem_mem hks))).1
      strict_descent := fun k hk _ heq ↦ by
        have hrel := (List.pairwise_iff_getElem.mp hp) k (k + 1) (by simp at hk; omega)
          (by simpa using hk) (by omega)
        simp only [List.getElem_map] at heq ⊢; rcases hrel with h | ⟨_, h⟩ <;> omega }
  left_inv r := RCSeq.ext (by simpa using List.map_snd_zip (le_of_eq r.length_eq.symm))
    (by simpa using List.map_fst_zip (le_of_eq r.length_eq))
  right_inv s := by ext1; simp [List.zip_map']

/-- **Billey–Jockusch–Stanley formula**:
$\mathfrak{S}_w = \sum_{r \in \mathrm{RC}(w)} x^{\mathrm{weight}(r)}$. -/
theorem bjs_formula (R : Type*) [CommRing R] (w : SymmInf) : schubertPoly R w = bjsPoly R w := by
  classical
  obtain ⟨N, hw⟩ := exists_mem_symmSubgroup w
  have hw' := symmSubgroup_mono (Nat.le_succ N) hw
  rw [schubertPoly_eq_sum_ncList_sublists R hw', bjsPoly_def, ← Finset.sum_coe_sort]
  let e : RCSeq w ≃
      ↥((ncList N).sublists.toFinset.filter fun s ↦ IsReducedWord w (s.map Prod.snd)) :=
    (rcSeqEquivSublist hw').trans
      ⟨fun s ↦ ⟨s.1, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr s.2.1, s.2.2⟩⟩,
       fun s ↦ ⟨s.1, List.mem_toFinset.mp (Finset.mem_filter.mp s.2).1,
         (Finset.mem_filter.mp s.2).2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  exact Fintype.sum_equiv e.symm _ _ fun s ↦ rfl

end RCSeqAndBJS

section ErratumTwo

/-- Erratum 2 variant of `RCSeq` using the source paper's reversed ascent condition
$i_k = i_{k+1} \implies a_k < a_{k+1}$ (`DualSchubNote.tex:265`). -/
@[ext] structure RCSeqLt (w : SymmInf) where
  /-- The underlying reduced word $(a_0, \dots, a_{p-1})$ for `w`. -/
  word : List ℕ
  /-- The sequence $(i_0, \dots, i_{p-1})$. -/
  compat : List ℕ
  /-- Proof that `word` is a reduced word for `w`. -/
  isReduced : IsReducedWord w word
  /-- Equal lengths `compat.length = word.length`. -/
  length_eq : compat.length = word.length
  /-- Weak monotonicity $i_k \le i_{k+1}$. -/
  mono : ∀ k (hk : k + 1 < compat.length), compat[k] ≤ compat[k + 1]
  /-- Upper bound $i_k \le a_k$. -/
  le_word : ∀ k (hk : k < compat.length) (hkw : k < word.length), compat[k] ≤ word[k]
  /-- Reversed condition $i_k = i_{k+1} \implies a_k < a_{k+1}$ from `DualSchubNote.tex:265`. -/
  strict_ascent : ∀ k (hk : k + 1 < compat.length) (hkw : k + 1 < word.length),
    compat[k] = compat[k + 1] → word[k] < word[k + 1]

/-- Finiteness of `RCSeqLt w` for every `w : SymmInf`. -/
theorem finite_rcSeqLt (w : SymmInf) : Finite (RCSeqLt w) :=
  @Finite.of_injective _ _ (finite_pair_of_bounded w).to_subtype
    (fun r : RCSeqLt w ↦ ⟨(r.word, r.compat), r.isReduced, r.length_eq, r.le_word⟩) fun _ _ h ↦
      RCSeqLt.ext (congrArg (Prod.fst ∘ Subtype.val) h) (congrArg (Prod.snd ∘ Subtype.val) h)

/-- Fintype instance for `RCSeqLt w`. -/
noncomputable instance instFintypeRCSeqLt (w : SymmInf) : Fintype (RCSeqLt w) :=
  @Fintype.ofFinite (RCSeqLt w) (finite_rcSeqLt w)

/-- Sum over `RCSeqLt w` corresponding to the flawed condition at `DualSchubNote.tex:265`. -/
noncomputable def bjsPolyLt (R : Type*) [CommRing R] (w : SymmInf) : MvPolynomial ℕ R :=
  ∑ r : RCSeqLt w, (r.compat.map MvPolynomial.X).prod

/-- Definitional unfolding of `bjsPolyLt`. -/
lemma bjsPolyLt_def (R : Type*) [CommRing R] (w : SymmInf) :
    bjsPolyLt R w = ∑ r : RCSeqLt w, (r.compat.map MvPolynomial.X).prod := (rfl)

private lemma word_eq_two_of_isReduced {w : SymmInf} (hw : w ∈ symmSubgroup 3)
    (hlen : coxeterLength w = 2) {a : List ℕ} (ha : IsReducedWord w a) :
    a = [0, 1] ∨ a = [1, 0] := by
  have hlen_a := ha.2
  rcases a with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hlen_a
  all_goals try omega
  have hx := Nat.lt_of_succ_lt_succ
    (mem_of_isReducedWord_of_mem_symmSubgroup hw ha (r := x) (by simp))
  have hy := Nat.lt_of_succ_lt_succ
    (mem_of_isReducedWord_of_mem_symmSubgroup hw ha (r := y) (by simp))
  have hne : x ≠ y := fun he ↦ by
    subst he; have h2 := ha.2
    rw [← ha.1, show wordProd [x, x] = 1 by simp [wordProd_cons, wordProd_nil],
      coxeterLength_one] at h2; simp at h2
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
    rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> simp_all

private def mkRCLt2 {w : SymmInf} {a b : ℕ} (hr : IsReducedWord w [a, b]) (i₀ i₁ : ℕ)
    (hm : i₀ ≤ i₁) (h0 : i₀ ≤ a) (h1 : i₁ ≤ b) (hd : i₀ = i₁ → a < b) : RCSeqLt w where
  word := [a, b]; compat := [i₀, i₁]; isReduced := hr; length_eq := rfl
  mono := fun k hk ↦ by rcases (show k = 0 by simp at hk; omega) with rfl; exact hm
  le_word := fun k hk _ ↦ by
    rcases (show k = 0 ∨ k = 1 by simp at hk; omega) with rfl | rfl <;> assumption
  strict_ascent := fun k hk _ heq ↦ by
    rcases (show k = 0 by simp at hk; omega) with rfl; exact hd heq

private lemma rcLt2_compat {w : SymmInf} {a b : ℕ} (hred : ∀ l, IsReducedWord w l → l = [a, b])
    (r : RCSeqLt w) : ∃ i₀ i₁, r.word = [a, b] ∧ r.compat = [i₀, i₁] ∧ i₀ ≤ i₁ ∧ i₀ ≤ a ∧
      i₁ ≤ b ∧ (i₀ = i₁ → a < b) := by
  have hw := hred r.word r.isReduced
  rcases r with ⟨word, compat, isR, hlen, hm, hle, hsa⟩; dsimp only at hw ⊢; subst hw
  rcases compat with _ | ⟨i₀, _ | ⟨i₁, _ | _⟩⟩ <;> simp only [List.length_cons, List.length_nil]
    at hlen hm hle hsa
  all_goals try omega
  exact ⟨i₀, i₁, rfl, rfl, hm 0 (by omega), hle 0 (by omega) (by omega),
    hle 1 (by omega) (by omega), fun he ↦ hsa 0 (by omega) (by omega) he⟩

/-- **Erratum 2 counterexample** (`DualSchubNote.tex:265`): the condition
`i_k = i_{k+1} \implies a_k < a_{k+1}` fails for both `s_1 s_0` and `s_0 s_1`. -/
theorem bjs_lt_counterexample :
    bjsPolyLt ℚ (simpleReflection 1 * simpleReflection 0) = 0 ∧
      bjsPolyLt ℚ (simpleReflection 1 * simpleReflection 0) ≠
        schubertPoly ℚ (simpleReflection 1 * simpleReflection 0) ∧
      bjsPolyLt ℚ (simpleReflection 0 * simpleReflection 1) =
        MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 ∧
      bjsPolyLt ℚ (simpleReflection 0 * simpleReflection 1) ≠
        schubertPoly ℚ (simpleReflection 0 * simpleReflection 1) := by
  classical
  set w₁ := simpleReflection 1 * simpleReflection 0
  set w₂ := simpleReflection 0 * simpleReflection 1
  have hlen1 : coxeterLength w₁ = 2 := coxeterLength_sr_mul_sr (by omega)
  have hlen2 : coxeterLength w₂ = 2 := coxeterLength_sr_mul_sr (by omega)
  have hne : w₁ ≠ w₂ := fun h ↦ by
    have h0 := congrArg (fun x : SymmInf ↦ (x : Equiv.Perm ℕ) 0) h
    simp [w₁, w₂, Subgroup.coe_mul, Equiv.Perm.coe_mul, coe_simpleReflection] at h0
  have hw₁ : w₁ ∈ symmSubgroup 3 := mul_mem ((simpleReflection_mem_symmSubgroup_iff 1 3).mpr
    (by omega)) ((simpleReflection_mem_symmSubgroup_iff 0 3).mpr (by omega))
  have hw₂ : w₂ ∈ symmSubgroup 3 := mul_mem ((simpleReflection_mem_symmSubgroup_iff 0 3).mpr
    (by omega)) ((simpleReflection_mem_symmSubgroup_iff 1 3).mpr (by omega))
  have hred₁ : ∀ a, IsReducedWord w₁ a → a = [1, 0] := fun a ha ↦
    (word_eq_two_of_isReduced hw₁ hlen1 ha).resolve_left fun h ↦
      hne (by rw [h] at ha; simpa [wordProd_cons, wordProd_nil] using ha.1.symm)
  have hred₂ : ∀ a, IsReducedWord w₂ a → a = [0, 1] := fun a ha ↦
    (word_eq_two_of_isReduced hw₂ hlen2 ha).resolve_right fun h ↦
      hne (by rw [h] at ha; simpa [wordProd_cons, wordProd_nil] using ha.1)
  have hlt1_empty : IsEmpty (RCSeqLt w₁) := ⟨fun r ↦ by
    obtain ⟨i₀, i₁, _, _, hm, _, h1, hd⟩ := rcLt2_compat hred₁ r; have := hd (by omega); omega⟩
  have hlt1 : bjsPolyLt ℚ w₁ = 0 := by rw [bjsPolyLt_def, Fintype.sum_empty]
  have hschub1 : schubertPoly ℚ w₁ = MvPolynomial.X 0 ^ 2 := by
    refine sub_eq_zero.mp <| eq_zero_of_constantCoeff_eq_zero_of_forall_adjNatDivDiff_eq_zero
      (by rw [map_sub, constantCoeff_schubertPoly, ite_eq_right (by
        intro h; have h0 := congrArg (fun x : SymmInf ↦ (x : Equiv.Perm ℕ) 0) h
        simp [w₁, Subgroup.coe_mul, coe_simpleReflection] at h0)]; simp) fun r ↦ ?_
    rw [map_sub, adjNatDivDiff_schubertPoly]
    rcases eq_or_ne r 0 with rfl | hr
    · rw [ite_eq_left (by simp [w₁, hlen1, mul_assoc, simpleReflection_mul_self,
          coxeterLength_simpleReflection]),
        show w₁ * simpleReflection 0 = simpleReflection 1 by
          simp [w₁, mul_assoc, simpleReflection_mul_self],
        schubertPoly_simpleReflection, Finset.sum_range_succ, Finset.sum_range_one,
        show adjNatDivDiff ℚ 0 (MvPolynomial.X 0 ^ 2) =
          MvPolynomial.X 0 + MvPolynomial.X 1 from (adjNatDivDiff_eq_iff 0).mpr (by
          simp [Equiv.swap_apply_left]; ring), sub_self]
    · have hgt : coxeterLength w₁ < coxeterLength (w₁ * simpleReflection r) :=
        coxeterLength_lt_mul_simpleReflection_iff.mpr (by
          rcases (by omega : r = 1 ∨ r = 2 ∨ 3 ≤ r) with rfl | rfl | hr3
          · simp [w₁, Subgroup.coe_mul, Equiv.Perm.coe_mul, coe_simpleReflection,
              Equiv.swap_apply_def]
          · simp [w₁, Subgroup.coe_mul, Equiv.Perm.coe_mul, coe_simpleReflection,
              Equiv.swap_apply_def]
          · have h0 : r ≠ 0 := by omega
            have h1 : r ≠ 1 := by omega
            have h2 : r ≠ 2 := by omega
            have h5 : r + 1 ≠ 2 := by omega
            simp [w₁, Subgroup.coe_mul, Equiv.Perm.coe_mul, coe_simpleReflection,
              Equiv.swap_apply_def, h0, h1, h2, h5])
      rw [ite_eq_right (not_lt.mpr hgt.le), show adjNatDivDiff ℚ r (MvPolynomial.X 0 ^ 2) = 0
        from (adjNatDivDiff_eq_zero_iff r).mpr (by
          simp [Equiv.swap_apply_of_ne_of_ne (by omega : 0 ≠ r) (by omega : 0 ≠ r + 1)]),
        sub_self]
  let hr₂ : IsReducedWord w₂ [0, 1] :=
    ⟨by simp [w₂, wordProd_cons, wordProd_nil], by simp [w₂, hlen2]⟩
  let r00 := mkRCLt2 hr₂ 0 0 le_rfl le_rfl (by omega) (fun _ ↦ by omega)
  let r01 := mkRCLt2 hr₂ 0 1 (by omega) le_rfl le_rfl (fun h ↦ by simp at h)
  have hne01 : r01 ≠ r00 := fun h ↦ by
    have := congrArg RCSeqLt.compat h; simp [r01, r00, mkRCLt2] at this
  let hlt2_equiv : RCSeqLt w₂ ≃ Bool :=
    { toFun := fun r ↦ decide (r = r00), invFun := fun b ↦ if b then r00 else r01
      left_inv := fun r ↦ by
        obtain ⟨i₀, i₁, hw, hc, hm, h0, h1, _⟩ := rcLt2_compat hred₂ r
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h10 | h11
        · obtain rfl : i₁ = 0 := h10; obtain rfl : i₀ = 0 := by omega
          have hr : r = r00 := RCSeqLt.ext hw hc; simp [hr]
        · obtain rfl : i₁ = 1 := h11; obtain rfl : i₀ = 0 := by omega
          have hr : r = r01 := RCSeqLt.ext hw hc; simp [hr, hne01]
      right_inv := fun b ↦ by cases b <;> simp [hne01] }
  have hlt2 : bjsPolyLt ℚ w₂ = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 := by
    rw [bjsPolyLt_def, ← Fintype.sum_equiv hlt2_equiv.symm
      (fun b ↦ ((if b then r00 else r01).compat.map MvPolynomial.X).prod)
      (fun r ↦ (r.compat.map MvPolynomial.X).prod) (fun b ↦ by cases b <;> rfl)]
    simp [r00, r01, mkRCLt2, pow_two]
  have hschub2 : schubertPoly ℚ w₂ = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    refine sub_eq_zero.mp <| eq_zero_of_constantCoeff_eq_zero_of_forall_adjNatDivDiff_eq_zero
      (by rw [map_sub, constantCoeff_schubertPoly, ite_eq_right (by
        intro h; have h0 := congrArg (fun x : SymmInf ↦ (x : Equiv.Perm ℕ) 0) h
        simp [w₂, Subgroup.coe_mul, coe_simpleReflection] at h0)]; simp) fun r ↦ ?_
    rw [map_sub, adjNatDivDiff_schubertPoly]
    rcases eq_or_ne r 1 with rfl | hr
    · rw [ite_eq_left (by simp [w₂, hlen2, mul_assoc, simpleReflection_mul_self,
          coxeterLength_simpleReflection]),
        show w₂ * simpleReflection 1 = simpleReflection 0 by
          simp [w₂, mul_assoc, simpleReflection_mul_self],
        schubertPoly_simpleReflection_zero,
        show adjNatDivDiff ℚ 1 (MvPolynomial.X 0 * MvPolynomial.X 1) = MvPolynomial.X 0 from
          (adjNatDivDiff_eq_iff 1).mpr (by
            simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne]; ring), sub_self]
    · have hgt : coxeterLength w₂ < coxeterLength (w₂ * simpleReflection r) :=
        coxeterLength_lt_mul_simpleReflection_iff.mpr (by
          rcases (by omega : r = 0 ∨ r = 2 ∨ 3 ≤ r) with rfl | rfl | hr3
          · simp [w₂, Subgroup.coe_mul, coe_simpleReflection]
          · simp [w₂, Subgroup.coe_mul, Equiv.Perm.coe_mul, coe_simpleReflection,
              Equiv.swap_apply_def]
          · have h0 : r ≠ 0 := by omega
            have h1 : r ≠ 1 := by omega
            have h2 : r ≠ 2 := by omega
            have h5 : r + 1 ≠ 2 := by omega
            simp [w₂, Subgroup.coe_mul, Equiv.Perm.coe_mul, coe_simpleReflection,
              Equiv.swap_apply_def, h0, h1, h2, h5])
      rw [ite_eq_right (not_lt.mpr hgt.le),
        show adjNatDivDiff ℚ r (MvPolynomial.X 0 * MvPolynomial.X 1) = 0 from
          (adjNatDivDiff_eq_zero_iff r).mpr (by
            rcases eq_or_ne r 0 with rfl | hr0
            · simp [Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]
            · simp only [map_mul, MvPolynomial.rename_X]
              rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
                Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]),
        sub_self]
  refine ⟨hlt1, fun h ↦ ?_, hlt2, fun h ↦ ?_⟩
  · have he := congrArg (MvPolynomial.eval fun _ ↦ (1 : ℚ)) h; rw [hlt1, hschub1] at he; simp at he
  · have he := congrArg (MvPolynomial.eval fun _ ↦ (1 : ℚ)) h; rw [hlt2, hschub2] at he; simp at he

end ErratumTwo

section BijectiveMonkAndBoundedBiwords

/-- A weight-preserving bijective witness for Monk's rule (`DualSchubNote.tex:277–284`). -/
structure MonkBijection (k : ℕ) (v : SymmInf) where
  /-- Bijection between `[k] × RC(v)` and `⋃_{v \xrightarrow{k} w} RC(w)`. -/
  toEquiv : Fin (k + 1) × RCSeq v ≃ Σ w : kBruhatCovers k v, RCSeq w.1
  /-- Preservation of monomial weights under `toEquiv`. -/
  weight_eq : ∀ (j : Fin (k + 1)) (r : RCSeq v),
    (toEquiv (j, r)).2.weight = Finsupp.single j.1 1 + r.weight

private lemma card_fiber_monk_eq (k : ℕ) (v : SymmInf) (α : ℕ →₀ ℕ) :
    Fintype.card {p : Fin (k + 1) × RCSeq v // Finsupp.single p.1.1 1 + p.2.weight = α} =
      Fintype.card {q : Σ w : kBruhatCovers k v, RCSeq w.1 // q.2.weight = α} := by
  classical
  have hmonk := congrArg (fun p : MvPolynomial ℕ ℤ ↦ p.coeff α) (monk_formula ℤ v k)
  have hL : (schubertPoly ℤ (simpleReflection k) * schubertPoly ℤ v).coeff α =
      (Fintype.card {p : Fin (k + 1) × RCSeq v // Finsupp.single p.1.1 1 + p.2.weight = α} : ℤ) :=
      by
    rw [schubertPoly_simpleReflection, bjs_formula, bjsPoly_def, ← Fin.sum_univ_eq_sum_range,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum, RCSeq.prod_X_eq_monomial,
      show ∀ (j : Fin (k + 1)) (r : RCSeq v),
          (MvPolynomial.X j.1 : MvPolynomial ℕ ℤ) * MvPolynomial.monomial r.weight 1 =
            MvPolynomial.monomial (Finsupp.single j.1 1 + r.weight) 1 from fun j r ↦ by
        rw [← pow_one (MvPolynomial.X j.1 : MvPolynomial ℕ ℤ), MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul]]
    rw [← Fintype.sum_prod_type' (fun (j : Fin (k + 1)) (r : RCSeq v) ↦
        MvPolynomial.monomial (Finsupp.single j.1 1 + r.weight) (1 : ℤ)),
      MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial, Finset.sum_boole, ← Fintype.card_subtype]
  have hR : (∑ w ∈ kBruhatCovers k v, schubertPoly ℤ w).coeff α =
      (Fintype.card {q : Σ w : kBruhatCovers k v, RCSeq w.1 // q.2.weight = α} : ℤ) := by
    rw [MvPolynomial.coeff_sum]; simp_rw [bjs_formula, coeff_bjsPoly]
    rw [← Finset.sum_coe_sort (kBruhatCovers k v), ← Nat.cast_sum, ← Fintype.card_sigma]
    exact congrArg Nat.cast <| (Fintype.card_congr
      (⟨fun ⟨⟨w, r⟩, hr⟩ ↦ ⟨w, ⟨r, hr⟩⟩, fun ⟨w, ⟨r, hr⟩⟩ ↦ ⟨⟨w, r⟩, hr⟩,
        fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩ :
        {q : Σ w : kBruhatCovers k v, RCSeq w.1 // q.2.weight = α} ≃
          Σ w : kBruhatCovers k v, {r : RCSeq w.1 // r.weight = α})).symm
  rw [hL, hR] at hmonk; exact Int.ofNat.inj hmonk

/-- Fiberwise weight-preserving Monk bijection constructed from `monk_formula`, `bjs_formula`,
and `coeff_bjsPoly`. -/
noncomputable def fiberMonkBijection (k : ℕ) (v : SymmInf) : MonkBijection k v :=
  let fA : Fin (k + 1) × RCSeq v → (ℕ →₀ ℕ) := fun p ↦ Finsupp.single p.1.1 1 + p.2.weight
  let fB : (Σ w : kBruhatCovers k v, RCSeq w.1) → (ℕ →₀ ℕ) := fun q ↦ q.2.weight
  let eFib : ∀ α : ℕ →₀ ℕ, {p // fA p = α} ≃ {q // fB q = α} := fun α ↦
    @Fintype.equivOfCardEq _ _ (Fintype.ofFinite _) (Fintype.ofFinite _)
      (by convert card_fiber_monk_eq k v α)
  { toEquiv := (Equiv.sigmaFiberEquiv fA).symm.trans
      ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv fB))
    weight_eq := fun j r ↦ (eFib (fA (j, r)) ⟨(j, r), rfl⟩).2 }

/-- A bounded biword of length `n`: pairs `(i_m, d_m)` with `i_m ≤ d_m` (`DualSchubNote.tex:343`).
-/
@[expose] def BoundedBiword (n : ℕ) : Type := Fin n → {p : ℕ × ℕ // p.1 ≤ p.2}

/-- The top word $(i_0, \dots, i_{n-1})$ of a bounded biword. -/
def BoundedBiword.xWord {n : ℕ} (b : BoundedBiword n) : List ℕ := List.ofFn fun i ↦ (b i).1.1

/-- Definitional unfolding of `BoundedBiword.xWord`. -/
lemma BoundedBiword.xWord_def {n : ℕ} (b : BoundedBiword n) :
    b.xWord = List.ofFn fun i ↦ (b i).1.1 := (rfl)

/-- The bottom word $(d_0, \dots, d_{n-1})$ of a bounded biword. -/
def BoundedBiword.dWord {n : ℕ} (b : BoundedBiword n) : List ℕ := List.ofFn fun i ↦ (b i).1.2

/-- Definitional unfolding of `BoundedBiword.dWord`. -/
lemma BoundedBiword.dWord_def {n : ℕ} (b : BoundedBiword n) :
    b.dWord = List.ofFn fun i ↦ (b i).1.2 := (rfl)

/-- The $x$-exponent weight $\sum_m e_{i_m}$ of a bounded biword. -/
noncomputable def BoundedBiword.xWeight {n : ℕ} (b : BoundedBiword n) : ℕ →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single (b i).1.1 1

/-- Definitional unfolding of `BoundedBiword.xWeight`. -/
lemma BoundedBiword.xWeight_def {n : ℕ} (b : BoundedBiword n) :
    b.xWeight = ∑ i : Fin n, Finsupp.single (b i).1.1 1 := (rfl)

/-- The $y$-exponent weight $\sum_m e_{d_m}$ of a bounded biword. -/
noncomputable def BoundedBiword.yWeight {n : ℕ} (b : BoundedBiword n) : ℕ →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single (b i).1.2 1

/-- Definitional unfolding of `BoundedBiword.yWeight`. -/
lemma BoundedBiword.yWeight_def {n : ℕ} (b : BoundedBiword n) :
    b.yWeight = ∑ i : Fin n, Finsupp.single (b i).1.2 1 := (rfl)

end BijectiveMonkAndBoundedBiwords

end Papers.arxiv_2311_18099
