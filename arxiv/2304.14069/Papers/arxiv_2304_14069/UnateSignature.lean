module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniruddha Biswas, Palash Sarkar, "Counting
   unate and balanced monotone Boolean functions", arXiv:2304.14069 (v1),
   https://arxiv.org/abs/2304.14069. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14069.Concatenation
public import Papers.arxiv_2304_14069.VariableEquivalence

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Unate Signatures, Equation (16) Incompleteness, and Polarity-Vector Generation

Formalizes Subsection 4.3 of Biswas and Sarkar (`arXiv:2304.14069v1`):
soundness and $n = 3$ incompleteness of Eq. (16), plus the complete
polarity-vector generator recovering `[U]_n`, `[BU]_n`, $\mathsf{nd}\text{-}[U]_n$, and
$\mathsf{nd}\text{-}[BU]_n$ via Subsection 4.1 filtering.

## Main declarations

- `Papers.arxiv_2304_14069.PaperSig`, `Papers.arxiv_2304_14069.PaperSig.Matches`,
  `Papers.arxiv_2304_14069.paperBaseUnateOne`, `Papers.arxiv_2304_14069.paperGenPair`,
  `Papers.arxiv_2304_14069.paperGenPairSingle`, `Papers.arxiv_2304_14069.paperGenUnate`,
  `Papers.arxiv_2304_14069.paperGenUnateSingle`,
  `Papers.arxiv_2304_14069.paperSig_matches_of_mem_paperGenUnate`,
  `Papers.arxiv_2304_14069.isUnate_of_mem_paperGenUnate`: single-signature representation,
  recursive generator, and soundness.
- `Papers.arxiv_2304_14069.eq16MissingG`, `Papers.arxiv_2304_14069.eq16MissingH`,
  `Papers.arxiv_2304_14069.eq16MissingF`, `Papers.arxiv_2304_14069.eq16Missing_bitStrings`,
  `Papers.arxiv_2304_14069.isUnate_eq16MissingF`,
  `Papers.arxiv_2304_14069.paperGenUnate_two_eq16MissingG`,
  `Papers.arxiv_2304_14069.paperGenUnate_two_eq16MissingH`,
  `Papers.arxiv_2304_14069.eq16MissingF_not_mem_paperGenUnate`,
  `Papers.arxiv_2304_14069.eq16MissingF_not_mem_paperGenUnateSingle`,
  `Papers.arxiv_2304_14069.exists_unate_not_mem_paperGenUnate`: $n = 3$ witness (`11001101`)
  refuting completeness of the single-signature generator.
- `Papers.arxiv_2304_14069.HasPolarity`, `Papers.arxiv_2304_14069.hasPolarity_concatFun_iff`,
  `Papers.arxiv_2304_14069.hasPolarity_iff_monotone_xorShift`,
  `Papers.arxiv_2304_14069.genUnatePairStep`, `Papers.arxiv_2304_14069.genUnatePairs`,
  `Papers.arxiv_2304_14069.genUnate`, `Papers.arxiv_2304_14069.genBalancedUnate`,
  `Papers.arxiv_2304_14069.mem_genUnatePairs_iff_hasPolarity`,
  `Papers.arxiv_2304_14069.isUnate_iff_mem_genUnate`: complete polarity-vector characterization
  and recursive generator.
- `Papers.arxiv_2304_14069.filterEquivReps_genUnate_length`,
  `Papers.arxiv_2304_14069.filterEquivReps_genBalancedUnate_length`,
  `Papers.arxiv_2304_14069.ndEquivCountU_succ_eq_sub_filterEquivReps`,
  `Papers.arxiv_2304_14069.ndEquivCountBU_succ_eq_sub_filterEquivReps`,
  `Papers.arxiv_2304_14069.unate_equiv_small_counts`: equivalence-class count recovery and
  low-arity verifications ($n \le 2$).

## Source correspondence

`main.tex` (`arXiv:2304.14069v1`):

- Subsection 4.3 (`\label{subsec-unate-eq}`, `main.tex:705-744`):
  `PaperSig`, `PaperSig.Matches`, `exists_paperSig_matches_bits_ne`, `paperBaseUnateOne`,
  `paperGenPair`, `paperGenPairSingle`, `paperGenUnate`, `paperGenUnateSingle`,
  `paperSig_matches_of_mem_paperGenUnate`, `isUnate_of_mem_paperGenUnate`, `eq16MissingG`,
  `eq16MissingH`, `eq16MissingF`, `exists_unate_not_mem_paperGenUnate`.
- Repaired recursive generation via Proposition 5 (`\label{unate_proposition}`,
  `main.tex:365-385`), Subsection 4.1 filtering (`\label{subsec-filter}`, `main.tex:747,
  771-773`), and Proposition 9 (`\label{prop-nd-eq}`, `main.tex:748, 773`): `HasPolarity`,
  `hasPolarity_concatFun_iff`, `genUnatePairStep`, `genUnatePairs`, `genUnate`,
  `genBalancedUnate`, `mem_genUnatePairs_iff_hasPolarity`, `isUnate_iff_mem_genUnate`,
  `filterEquivReps_genUnate_length`, `filterEquivReps_genBalancedUnate_length`,
  `ndEquivCountU_succ_eq_sub_filterEquivReps`, `ndEquivCountBU_succ_eq_sub_filterEquivReps`.
- Tables 6 and 7 (`\label{tab-u-eq}`, `main.tex:758-766, 782-789`):
  `unate_equiv_small_counts`.

## Formalization Notes

- `main.tex:705-744` assigns one signature per non-constant unate function,
  so `eq16MissingG` (`1100`) gets `00` and `eq16MissingH` (`1101`) gets `01`, omitting
  `eq16MissingF` (`11001101`), as proved in `eq16MissingF_not_mem_paperGenUnate` and
  `eq16MissingF_not_mem_paperGenUnateSingle`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2304_14069

open BooleanFunction

/-! ### Part A: Paper Signature Algorithm (`PaperSig`, Eq. (16)) -/

/-- Unate signature $\mathrm{sig}(f) \in \{\mathfrak{z}, \mathfrak{o}\} \cup \{0, 1\}^n$. -/
inductive PaperSig (n : ℕ) : Type
  | zeroConst
  | oneConst
  | bits (α : Fin n → Bool)
  deriving DecidableEq

/-- Compatibility predicate for `PaperSig` matching constant and non-constant unate polarity
signs. -/
def PaperSig.Matches {n : ℕ} (f : (Fin n → Bool) → Bool) : PaperSig n → Prop
  | .zeroConst => f = fun _ ↦ false
  | .oneConst => f = fun _ ↦ true
  | .bits α => (f ≠ fun _ ↦ false) ∧ (f ≠ fun _ ↦ true) ∧
      ∀ i : Fin n, (α i = true → IsMonoIncAt f i) ∧ (α i = false → IsMonoDecAt f i)

lemma paperSig_matches_def {n : ℕ} (f : (Fin n → Bool) → Bool) (s : PaperSig n) :
    PaperSig.Matches f s = match s with
      | .zeroConst => f = fun _ ↦ false
      | .oneConst => f = fun _ ↦ true
      | .bits α => (f ≠ fun _ ↦ false) ∧ (f ≠ fun _ ↦ true) ∧
          ∀ i : Fin n, (α i = true → IsMonoIncAt f i) ∧ (α i = false → IsMonoDecAt f i) := by
  cases s <;> rfl

@[simp, grind =] lemma paperSig_matches_zeroConst_iff {n : ℕ} {f : (Fin n → Bool) → Bool} :
    PaperSig.Matches f .zeroConst ↔ f = fun _ ↦ false := by rfl

@[simp, grind =] lemma paperSig_matches_oneConst_iff {n : ℕ} {f : (Fin n → Bool) → Bool} :
    PaperSig.Matches f .oneConst ↔ f = fun _ ↦ true := by rfl

@[simp, grind =] lemma paperSig_matches_bits_iff {n : ℕ} {f : (Fin n → Bool) → Bool}
    {α : Fin n → Bool} :
    PaperSig.Matches f (.bits α) ↔ (f ≠ fun _ ↦ false) ∧ (f ≠ fun _ ↦ true) ∧
      ∀ i : Fin n, (α i = true → IsMonoIncAt f i) ∧ (α i = false → IsMonoDecAt f i) := by rfl

/-- Every Boolean function matching some `PaperSig` is unate. -/
theorem PaperSig.Matches.isUnate {n : ℕ} {f : (Fin n → Bool) → Bool} {s : PaperSig n}
    (hs : PaperSig.Matches f s) : IsUnate f := by
  cases s with
  | zeroConst =>
    exact (paperSig_matches_zeroConst_iff.mp hs) ▸ IsUnate.of_monotone fun _ _ _ ↦ le_rfl
  | oneConst =>
    exact (paperSig_matches_oneConst_iff.mp hs) ▸ IsUnate.of_monotone fun _ _ _ ↦ le_rfl
  | bits α =>
    rw [paperSig_matches_bits_iff] at hs; rw [isUnate_iff]; intro i
    cases hα : α i <;> [exact Or.inr ((hs.2.2 i).2 hα); exact Or.inl ((hs.2.2 i).1 hα)]

/-- Every unate $n$-variable Boolean function matches at least one `PaperSig`. -/
theorem IsUnate.exists_paperSig_matches {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : IsUnate f) :
    ∃ s : PaperSig n, PaperSig.Matches f s := by
  classical
  by_cases h0 : f = fun _ ↦ false
  · exact ⟨.zeroConst, h0⟩
  · by_cases h1 : f = fun _ ↦ true
    · exact ⟨.oneConst, h1⟩
    · exact ⟨.bits (fun i ↦ decide (IsMonoIncAt f i)), h0, h1, fun i ↦
        ⟨fun ht ↦ of_decide_eq_true ht,
         fun hfa ↦ ((isUnate_iff.mp hf) i).resolve_left (of_decide_eq_false hfa)⟩⟩

/-- Non-constant unate functions with a degenerate variable admit multiple distinct matching
signatures. -/
theorem exists_paperSig_matches_bits_ne :
    ∃ (f : (Fin 2 → Bool) → Bool) (α β : Fin 2 → Bool),
      α ≠ β ∧ PaperSig.Matches f (.bits α) ∧ PaperSig.Matches f (.bits β) := by
  let f : (Fin 2 → Bool) → Bool := fun x ↦ !(x 0)
  have hne0 : f ≠ fun _ ↦ false := fun h ↦ by simpa [f] using congr_fun h ![false, false]
  have hne1 : f ≠ fun _ ↦ true := fun h ↦ by simpa [f] using congr_fun h ![true, false]
  have hd0 : IsMonoDecAt f 0 := isMonoDecAt_iff.mpr fun _ ↦ by simp [f]
  have hi1 : IsMonoIncAt f 1 := isMonoIncAt_iff.mpr fun _ ↦ by simp [f]
  have hd1 : IsMonoDecAt f 1 := isMonoDecAt_iff.mpr fun _ ↦ by simp [f]
  refine ⟨f, ![false, false], ![false, true], fun h ↦ by simpa using congr_fun h 1,
    ⟨hne0, hne1, fun i ↦ by fin_cases i <;>
      exact ⟨fun h ↦ by simp at h, fun _ ↦ by first | exact hd0 | exact hd1⟩⟩,
    ⟨hne0, hne1, fun i ↦ by fin_cases i <;>
      [exact ⟨fun h ↦ by simp at h, fun _ ↦ hd0⟩; exact ⟨fun _ ↦ hi1, fun h ↦ by simp at h⟩]⟩⟩

/-- Base list of 1-variable unate function-signature pairs. -/
def paperBaseUnateOne : List (((Fin 1 → Bool) → Bool) × PaperSig 1) :=
  [ (fun _ ↦ false, .zeroConst), (fun x ↦ x 0, .bits ![true]),
    (fun x ↦ !(x 0), .bits ![false]), (fun _ ↦ true, .oneConst) ]

lemma paperBaseUnateOne_def :
    paperBaseUnateOne =
      [ (fun _ ↦ false, .zeroConst), (fun x ↦ x 0, .bits ![true]),
        (fun x ↦ !(x 0), .bits ![false]), (fun _ ↦ true, .oneConst) ] := by rfl

private noncomputable def paperGenPairWith (multiOnEq : Bool) {n : ℕ}
    (p q : ((Fin n → Bool) → Bool) × PaperSig n) :
    List (((Fin (n + 1) → Bool) → Bool) × PaperSig (n + 1)) := by
  classical
  let f := concatFun p.1 q.1
  exact match p.2, q.2 with
  | .zeroConst, .zeroConst => [(f, .zeroConst)]
  | .oneConst, .oneConst => [(f, .oneConst)]
  | .zeroConst, .oneConst => [(f, .bits (fun _ ↦ true))]
  | .oneConst, .zeroConst => [(f, .bits (fun _ ↦ false))]
  | .zeroConst, .bits α | .bits α, .oneConst => [(f, .bits (Fin.cons true α))]
  | .oneConst, .bits α | .bits α, .zeroConst => [(f, .bits (Fin.cons false α))]
  | .bits α, .bits β => if α = β then if multiOnEq then
      (if p.1 ≤ q.1 then [(f, .bits (Fin.cons true α))] else []) ++
      (if q.1 ≤ p.1 then [(f, .bits (Fin.cons false α))] else [])
    else if p.1 ≤ q.1 then [(f, .bits (Fin.cons true α))]
    else if q.1 ≤ p.1 then [(f, .bits (Fin.cons false α))] else [] else []

/-- Multi-branch single-signature pair step, emitting both `1 || α` and `0 || α` when
$\mathrm{sig}(g) = \mathrm{sig}(h) = \alpha$ and $g = h$. -/
noncomputable def paperGenPair {n : ℕ} (p q : ((Fin n → Bool) → Bool) × PaperSig n) :
    List (((Fin (n + 1) → Bool) → Bool) × PaperSig (n + 1)) := paperGenPairWith true p q

/-- Single-branch single-signature pair step, taking only $g \le h$ when $g = h$. -/
noncomputable def paperGenPairSingle {n : ℕ} (p q : ((Fin n → Bool) → Bool) × PaperSig n) :
    List (((Fin (n + 1) → Bool) → Bool) × PaperSig (n + 1)) := paperGenPairWith false p q

private noncomputable def paperGenUnateWith (multiOnEq : Bool) :
    (n : ℕ) → List (((Fin n → Bool) → Bool) × PaperSig n)
  | 0 => [(fun _ ↦ false, .zeroConst), (fun _ ↦ true, .oneConst)]
  | 1 => paperBaseUnateOne
  | n + 2 =>
    let prev := paperGenUnateWith multiOnEq (n + 1)
    prev.flatMap fun p ↦ prev.flatMap fun q ↦ paperGenPairWith multiOnEq p q

/-- Multi-branch single-signature recursive unate generator, extended to $n = 0$. -/
noncomputable def paperGenUnate (n : ℕ) : List (((Fin n → Bool) → Bool) × PaperSig n) :=
  paperGenUnateWith true n

/-- Single-branch single-signature recursive unate generator, extended to $n = 0$. -/
noncomputable def paperGenUnateSingle (n : ℕ) : List (((Fin n → Bool) → Bool) × PaperSig n) :=
  paperGenUnateWith false n

lemma paperGenUnate_two_eq : paperGenUnate 2 =
    paperBaseUnateOne.flatMap fun p ↦ paperBaseUnateOne.flatMap fun q ↦ paperGenPair p q := by rfl

lemma paperGenUnate_succ_succ_eq (n : ℕ) : paperGenUnate (n + 2) = (paperGenUnate (n + 1)).flatMap
    fun p ↦ (paperGenUnate (n + 1)).flatMap fun q ↦ paperGenPair p q := by rfl

private lemma paperGenPairSingle_subset_paperGenPair {n : ℕ}
    (p q : ((Fin n → Bool) → Bool) × PaperSig n) : paperGenPairSingle p q ⊆ paperGenPair p q := by
  intro x hx; rcases p with ⟨g, sg⟩; rcases q with ⟨h, sh⟩
  cases sg <;> cases sh <;> simp only [paperGenPairSingle, paperGenPair, paperGenPairWith] at hx ⊢
  all_goals first | exact hx | (split_ifs at hx ⊢ <;> simp_all)

/-- Every pair produced by `paperGenUnateSingle n` is also produced by `paperGenUnate n`. -/
theorem paperGenUnateSingle_subset_paperGenUnate : ∀ (n : ℕ),
    paperGenUnateSingle n ⊆ paperGenUnate n
  | 0 | 1 => fun _ h ↦ h
  | m + 2 => fun _ hx ↦ by
    rw [paperGenUnateSingle, paperGenUnateWith, List.mem_flatMap] at hx
    rcases hx with ⟨p, hp, hxq⟩; rcases List.mem_flatMap.mp hxq with ⟨q, hq, hmem⟩
    exact List.mem_flatMap.mpr ⟨p, paperGenUnateSingle_subset_paperGenUnate (m + 1) hp,
      List.mem_flatMap.mpr ⟨q, paperGenUnateSingle_subset_paperGenUnate (m + 1) hq,
        paperGenPairSingle_subset_paperGenPair p q hmem⟩⟩

private lemma fst_eq_concatFun_of_mem_paperGenPair {n : ℕ}
    {p q : ((Fin n → Bool) → Bool) × PaperSig n}
    {r : ((Fin (n + 1) → Bool) → Bool) × PaperSig (n + 1)}
    (hr : r ∈ paperGenPair p q) : r.1 = concatFun p.1 q.1 := by
  rcases p with ⟨g, sg⟩; rcases q with ⟨h, sh⟩
  cases sg <;> cases sh <;> simp only [paperGenPair, paperGenPairWith] at hr
  all_goals try (rcases List.mem_singleton.mp hr with rfl; rfl)
  rename_i α β; by_cases hα : α = β
  · simp only [hα, ↓reduceIte, List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hr
    rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  · simp [hα] at hr

private lemma const_coord {n : ℕ} (c : Bool) (α : Fin n → Bool) (i : Fin n) :
    (α i = true → IsMonoIncAt (fun _ ↦ c) i) ∧ (α i = false → IsMonoDecAt (fun _ ↦ c) i) :=
  ⟨fun _ ↦ isMonoIncAt_iff.mpr fun _ ↦ le_rfl, fun _ ↦ isMonoDecAt_iff.mpr fun _ ↦ le_rfl⟩

private lemma paperSig_matches_concatFun_bits_gen {n : ℕ}
    {g h : (Fin n → Bool) → Bool} (b : Bool) {α : Fin n → Bool}
    (hne0 : g ≠ (fun _ ↦ false) ∨ h ≠ (fun _ ↦ false))
    (hne1 : g ≠ (fun _ ↦ true) ∨ h ≠ (fun _ ↦ true)) (hord : if b then g ≤ h else h ≤ g)
    (hg : ∀ i : Fin n, (α i = true → IsMonoIncAt g i) ∧ (α i = false → IsMonoDecAt g i))
    (hh : ∀ i : Fin n, (α i = true → IsMonoIncAt h i) ∧ (α i = false → IsMonoDecAt h i)) :
    PaperSig.Matches (concatFun g h) (.bits (Fin.cons b α)) := by
  rw [paperSig_matches_bits_iff]
  have hne_c (c : Bool) (hne : g ≠ (fun _ ↦ c) ∨ h ≠ (fun _ ↦ c)) :
      concatFun g h ≠ fun _ ↦ c := fun hc ↦ by
    rcases hne with hg0 | hh0 <;>
      [exact hg0 (funext fun y ↦ by simpa using congr_fun hc (Fin.cons false y));
       exact hh0 (funext fun y ↦ by simpa using congr_fun hc (Fin.cons true y))]
  refine ⟨hne_c false hne0, hne_c true hne1, fun j ↦ Fin.cases ?_ (fun i ↦ ?_) j⟩
  · cases b <;> [exact ⟨fun h ↦ by simp at h, fun _ ↦ isMonoDecAt_concatFun_zero_iff.mpr hord⟩;
      exact ⟨fun _ ↦ isMonoIncAt_concatFun_zero_iff.mpr hord, fun h ↦ by simp at h⟩]
  · exact ⟨fun ht ↦ isMonoIncAt_concatFun_succ_iff.mpr
      ⟨(hg i).1 (by simpa using ht), (hh i).1 (by simpa using ht)⟩,
      fun hfa ↦ isMonoDecAt_concatFun_succ_iff.mpr
        ⟨(hg i).2 (by simpa using hfa), (hh i).2 (by simpa using hfa)⟩⟩

private lemma paperSig_matches_of_mem_paperGenPair {n : ℕ}
    {p q : ((Fin n → Bool) → Bool) × PaperSig n}
    {r : ((Fin (n + 1) → Bool) → Bool) × PaperSig (n + 1)}
    (hp : PaperSig.Matches p.1 p.2) (hq : PaperSig.Matches q.1 q.2)
    (hr : r ∈ paperGenPair p q) : PaperSig.Matches r.1 r.2 := by
  rcases p with ⟨g, sg⟩; rcases q with ⟨h, sh⟩; dsimp only at hp hq
  have htf : (fun _ : Fin n → Bool ↦ true) ≠ fun _ ↦ false :=
    fun h ↦ by cases congr_fun h (fun _ ↦ false)
  have hcons (b : Bool) : (fun _ : Fin (n + 1) ↦ b) = Fin.cons b (fun _ : Fin n ↦ b) := by
    ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
  cases sg <;> cases sh <;>
    (simp only [paperGenPair, paperGenPairWith] at hr
     try rcases List.mem_singleton.mp hr with rfl
     simp only [paperSig_matches_zeroConst_iff, paperSig_matches_oneConst_iff,
       paperSig_matches_bits_iff] at hp hq)
  · subst hp; subst hq; rw [paperSig_matches_zeroConst_iff]; ext x; cases hx : x 0 <;> simp [hx]
  · subst hp; subst hq; rw [hcons true]
    exact paperSig_matches_concatFun_bits_gen true (Or.inr htf) (Or.inl htf.symm)
      (fun _ ↦ Bool.false_le _) (const_coord false _) (const_coord true _)
  · subst hp; exact paperSig_matches_concatFun_bits_gen true (Or.inr hq.1) (Or.inl htf.symm)
      (fun _ ↦ Bool.false_le _) (const_coord false _) hq.2.2
  · subst hp; subst hq; rw [hcons false]
    exact paperSig_matches_concatFun_bits_gen false (Or.inl htf) (Or.inr htf.symm)
      (fun _ ↦ Bool.false_le _) (const_coord true _) (const_coord false _)
  · subst hp; subst hq; rw [paperSig_matches_oneConst_iff]; ext x; cases hx : x 0 <;> simp [hx]
  · subst hp; exact paperSig_matches_concatFun_bits_gen false (Or.inl htf) (Or.inr hq.2.1)
      (fun _ ↦ Bool.le_true _) (const_coord true _) hq.2.2
  · subst hq; exact paperSig_matches_concatFun_bits_gen false (Or.inl hp.1) (Or.inr htf.symm)
      (fun _ ↦ Bool.false_le _) hp.2.2 (const_coord false _)
  · subst hq; exact paperSig_matches_concatFun_bits_gen true (Or.inr htf) (Or.inl hp.2.1)
      (fun _ ↦ Bool.le_true _) hp.2.2 (const_coord true _)
  · rename_i α β; by_cases hα : α = β
    · subst hα
      simp only [↓reduceIte, List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hr
      rcases hr with ⟨hgh, rfl⟩ | ⟨hhg, rfl⟩ <;>
        [exact paperSig_matches_concatFun_bits_gen true (Or.inl hp.1) (Or.inl hp.2.1)
          hgh hp.2.2 hq.2.2;
         exact paperSig_matches_concatFun_bits_gen false (Or.inl hp.1) (Or.inl hp.2.1)
          hhg hp.2.2 hq.2.2]
    · simp [hα] at hr

private lemma paperSig_matches_paperBaseUnateOne {r : ((Fin 1 → Bool) → Bool) × PaperSig 1}
    (hr : r ∈ paperBaseUnateOne) : PaperSig.Matches r.1 r.2 := by
  simp only [paperBaseUnateOne_def, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> try (simp; done)
  · exact ⟨fun h ↦ by simpa using congr_fun h ![true],
      fun h ↦ by simpa using congr_fun h ![false], fun i ↦ by fin_cases i; exact
        ⟨fun _ ↦ isMonoIncAt_iff.mpr fun _ ↦ by simp, fun h ↦ by simp at h⟩⟩
  · exact ⟨fun h ↦ by simpa using congr_fun h ![false],
      fun h ↦ by simpa using congr_fun h ![true], fun i ↦ by fin_cases i; exact
        ⟨fun h ↦ by simp at h, fun _ ↦ isMonoDecAt_iff.mpr fun _ ↦ by simp⟩⟩

/-- Soundness of the single-signature generator: every emitted pair `(f, s)` matches `f`. -/
theorem paperSig_matches_of_mem_paperGenUnate : ∀ {n : ℕ}
    {f : (Fin n → Bool) → Bool} {s : PaperSig n}, (f, s) ∈ paperGenUnate n → PaperSig.Matches f s
  | 0, f, s, hmem => by
    simp only [paperGenUnate, paperGenUnateWith, List.mem_cons,
      List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h <;> cases h <;> simp
  | 1, _, _, hmem => paperSig_matches_paperBaseUnateOne hmem
  | m + 2, f, s, hmem => by
    rw [paperGenUnate_succ_succ_eq, List.mem_flatMap] at hmem
    rcases hmem with ⟨p, hp, hqmem⟩; rcases List.mem_flatMap.mp hqmem with ⟨q, hq, hr⟩
    exact paperSig_matches_of_mem_paperGenPair
      (paperSig_matches_of_mem_paperGenUnate hp) (paperSig_matches_of_mem_paperGenUnate hq) hr

/-- Every function emitted by `paperGenUnate n` (and hence `paperGenUnateSingle n`) is unate. -/
theorem isUnate_of_mem_paperGenUnate {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hmem : f ∈ (paperGenUnate n).map Prod.fst) : IsUnate f := by
  rcases List.mem_map.mp hmem with ⟨⟨g, sg⟩, hg, rfl⟩
  exact (paperSig_matches_of_mem_paperGenUnate hg).isUnate

/-! ### Part A (Erratum): Compiling Incompleteness Witness at $n = 3$ -/

/-- Left half `1100` ($g_0(x_2, x_3) = \overline{x_2}$) of the $n = 3$ Eq. (16) counterexample. -/
def eq16MissingG : (Fin 2 → Bool) → Bool := fun x ↦ !(x 0)

/-- Right half `1101` ($h_0(x_2, x_3) = \overline{x_2} \lor x_3$) of the counterexample. -/
def eq16MissingH : (Fin 2 → Bool) → Bool := fun x ↦ !(x 0) || x 1

/-- The $3$-variable unate function `11001101` ($g_0 \parallel h_0$) omitted by Eq. (16). -/
def eq16MissingF : (Fin 3 → Bool) → Bool := concatFun eq16MissingG eq16MissingH

lemma eq16MissingG_def : eq16MissingG = fun x : Fin 2 → Bool ↦ !(x 0) := by rfl
lemma eq16MissingH_def : eq16MissingH = fun x : Fin 2 → Bool ↦ !(x 0) || x 1 := by rfl
lemma eq16MissingF_def : eq16MissingF = concatFun eq16MissingG eq16MissingH := by rfl

lemma eq16MissingF_eq : eq16MissingF = fun x : Fin 3 → Bool ↦ !(x 1) || (x 0 && x 2) := by
  ext x; cases hx0 : x 0 <;>
    simp [eq16MissingF_def, eq16MissingG_def, eq16MissingH_def, hx0, Fin.tail]

/-- Bit-string values `1100`, `1101`, and `11001101` of the $n = 3$ counterexample. -/
theorem eq16Missing_bitStrings :
    bitString eq16MissingG = ![true, true, false, false] ∧
      bitString eq16MissingH = ![true, true, false, true] ∧
      bitString eq16MissingF = ![true, true, false, false, true, true, false, true] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext k <;> fin_cases k <;>
    simp only [bitString_apply, eq16MissingG_def, eq16MissingH_def, eq16MissingF_eq] <;> decide

/-- The $3$-variable witness `eq16MissingF` (`11001101`) is unate. -/
theorem isUnate_eq16MissingF : IsUnate eq16MissingF := by
  rw [eq16MissingF_def, isUnate_concatFun_iff, isUnate_iff, isUnate_iff]
  have hg0 : IsMonoDecAt eq16MissingG 0 := isMonoDecAt_iff.mpr fun _ ↦ by simp [eq16MissingG_def]
  have hg1 : IsMonoIncAt eq16MissingG 1 := isMonoIncAt_iff.mpr fun _ ↦ by simp [eq16MissingG_def]
  have hh0 : IsMonoDecAt eq16MissingH 0 :=
    isMonoDecAt_iff.mpr fun x ↦ by cases hx1 : x 1 <;> simp [eq16MissingH_def, hx1]
  have hh1 : IsMonoIncAt eq16MissingH 1 :=
    isMonoIncAt_iff.mpr fun x ↦ by cases hx0 : x 0 <;> simp [eq16MissingH_def, hx0]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, Or.inl fun x ↦ ?_⟩ <;> try fin_cases i
  exacts [Or.inr hg0, Or.inl hg1, Or.inr hh0, Or.inl hh1, Or.inr ⟨hg0, hh0⟩, Or.inl ⟨hg1, hh1⟩,
    by cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp [eq16MissingG_def, eq16MissingH_def, hx0, hx1]]

private lemma paperBaseUnateOne_unique {f : (Fin 1 → Bool) → Bool} {s : PaperSig 1}
    (hmem : (f, s) ∈ paperBaseUnateOne) :
    (f = (fun _ ↦ false) → s = .zeroConst) ∧ (f = (fun x ↦ x 0) → s = .bits ![true]) ∧
      (f = (fun _ ↦ true) → s = .oneConst) := by
  simp only [paperBaseUnateOne_def, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;>
    refine ⟨fun hf ↦ ?_, fun hf ↦ ?_, fun hf ↦ ?_⟩
  all_goals first | rfl |
    (have h0 := congr_fun hf ![false]; have h1 := congr_fun hf ![true]; simp at h0 h1)

private lemma paperGenUnate_two_concat_mem {g₁ h₁ : (Fin 1 → Bool) → Bool} {s : PaperSig 2}
    (hmem : (concatFun g₁ h₁, s) ∈ paperGenUnate 2) :
    ∃ sg₁ sh₁ : PaperSig 1, (g₁, sg₁) ∈ paperBaseUnateOne ∧
      (h₁, sh₁) ∈ paperBaseUnateOne ∧
      (concatFun g₁ h₁, s) ∈ paperGenPair (g₁, sg₁) (h₁, sh₁) := by
  rw [paperGenUnate_two_eq, List.mem_flatMap] at hmem
  rcases hmem with ⟨⟨g, sg⟩, hg, hq⟩; rcases List.mem_flatMap.mp hq with ⟨⟨h, sh⟩, hh, hr⟩
  have hcat := fst_eq_concatFun_of_mem_paperGenPair hr
  change concatFun g₁ h₁ = concatFun g h at hcat; rw [concatFun_inj] at hcat
  rcases hcat with ⟨rfl, rfl⟩; exact ⟨sg, sh, hg, hh, hr⟩

/-- In `paperGenUnate 2`, `eq16MissingG` (`1100`) gets only `.bits ![false, false]`. -/
theorem paperGenUnate_two_eq16MissingG {s : PaperSig 2}
    (hmem : (eq16MissingG, s) ∈ paperGenUnate 2) : s = .bits ![false, false] := by
  rw [show eq16MissingG = concatFun (fun _ : Fin 1 → Bool ↦ true) (fun _ ↦ false) by
    ext x; cases hx0 : x 0 <;> simp [eq16MissingG_def, hx0]] at hmem
  obtain ⟨sg₁, sh₁, hg₁, hh₁, hr⟩ := paperGenUnate_two_concat_mem hmem
  rw [(paperBaseUnateOne_unique hg₁).2.2 rfl, (paperBaseUnateOne_unique hh₁).1 rfl] at hr
  rcases Prod.mk.inj (List.mem_singleton.mp hr) with ⟨_, rfl⟩
  congr 1; ext i; fin_cases i <;> rfl

/-- In `paperGenUnate 2`, `eq16MissingH` (`1101`) gets only `.bits ![false, true]`. -/
theorem paperGenUnate_two_eq16MissingH {s : PaperSig 2}
    (hmem : (eq16MissingH, s) ∈ paperGenUnate 2) : s = .bits ![false, true] := by
  rw [show eq16MissingH = concatFun (fun _ : Fin 1 → Bool ↦ true) (fun x : Fin 1 → Bool ↦ x 0) by
    ext x; cases hx0 : x 0 <;> simp [eq16MissingH_def, hx0]; rfl] at hmem
  obtain ⟨sg₁, sh₁, hg₁, hh₁, hr⟩ := paperGenUnate_two_concat_mem hmem
  rw [(paperBaseUnateOne_unique hg₁).2.2 rfl, (paperBaseUnateOne_unique hh₁).2.1 rfl] at hr
  rcases Prod.mk.inj (List.mem_singleton.mp hr) with ⟨_, rfl⟩; rfl

/-- `eq16MissingF` (`11001101`) is absent from `(paperGenUnate 3).map Prod.fst`, refuting
completeness of the multi-branch single-signature generator even when both branches are emitted on
$g = h$. -/
theorem eq16MissingF_not_mem_paperGenUnate : eq16MissingF ∉ (paperGenUnate 3).map Prod.fst := by
  intro hmem; rcases List.mem_map.mp hmem with ⟨⟨f, sf⟩, hfs, rfl⟩
  rw [paperGenUnate_succ_succ_eq, List.mem_flatMap] at hfs
  rcases hfs with ⟨⟨g, sg⟩, hg, hq⟩; rcases List.mem_flatMap.mp hq with ⟨⟨h, sh⟩, hh, hr⟩
  have hcat := fst_eq_concatFun_of_mem_paperGenPair hr
  change eq16MissingF = concatFun g h at hcat; rw [eq16MissingF_def, concatFun_inj] at hcat
  rcases hcat with ⟨rfl, rfl⟩
  rw [paperGenUnate_two_eq16MissingG hg, paperGenUnate_two_eq16MissingH hh] at hr
  have hne : (![false, false] : Fin 2 → Bool) ≠ ![false, true] :=
    fun heq ↦ by have := congr_fun heq 1; simp at this
  simp [paperGenPair, paperGenPairWith, hne] at hr

/-- `eq16MissingF` (`11001101`) is also absent from `paperGenUnateSingle 3`. -/
theorem eq16MissingF_not_mem_paperGenUnateSingle :
    eq16MissingF ∉ (paperGenUnateSingle 3).map Prod.fst := fun hmem ↦
  let ⟨⟨_, _⟩, hfs, hfeq⟩ := List.mem_map.mp hmem
  eq16MissingF_not_mem_paperGenUnate
    (List.mem_map.mpr ⟨_, paperGenUnateSingle_subset_paperGenUnate 3 hfs, hfeq⟩)

/-- At $n = 3$, there exists a unate function omitted by both single-signature generator
variants. -/
theorem exists_unate_not_mem_paperGenUnate :
    ∃ f : (Fin 3 → Bool) → Bool,
      IsUnate f ∧ f ∉ (paperGenUnate 3).map Prod.fst ∧ f ∉ (paperGenUnateSingle 3).map Prod.fst :=
  ⟨eq16MissingF, isUnate_eq16MissingF, eq16MissingF_not_mem_paperGenUnate,
    eq16MissingF_not_mem_paperGenUnateSingle⟩

/-! ### Part B: Complete Polarity-Vector Recursive Unate Generator -/

/-- Polarity-vector predicate: $f$ is increasing at $i$ if $\alpha_i = \mathrm{true}$ and
decreasing at $i$ if $\alpha_i = \mathrm{false}$. -/
def HasPolarity {n : ℕ} (f : (Fin n → Bool) → Bool) (α : Fin n → Bool) : Prop :=
  ∀ i : Fin n, if α i then IsMonoIncAt f i else IsMonoDecAt f i

lemma hasPolarity_def {n : ℕ} (f : (Fin n → Bool) → Bool) (α : Fin n → Bool) :
    HasPolarity f α = ∀ i : Fin n, if α i then IsMonoIncAt f i else IsMonoDecAt f i := by rfl

@[simp, grind =] lemma hasPolarity_iff {n : ℕ} {f : (Fin n → Bool) → Bool} {α : Fin n → Bool} :
    HasPolarity f α ↔ ∀ i : Fin n, if α i then IsMonoIncAt f i else IsMonoDecAt f i := by rfl

lemma hasPolarity_zero (f : (Fin 0 → Bool) → Bool) (α : Fin 0 → Bool) :
    HasPolarity f α := fun i ↦ i.elim0

/-- Any function admitting a polarity vector $\alpha$ is unate. -/
theorem HasPolarity.isUnate {n : ℕ} {f : (Fin n → Bool) → Bool} {α : Fin n → Bool}
    (hp : HasPolarity f α) : IsUnate f := by
  rw [isUnate_iff]; intro i; have hi := hasPolarity_iff.mp hp i
  cases hα : α i <;> simp only [hα, Bool.false_eq_true, ↓reduceIte] at hi
  exacts [Or.inr hi, Or.inl hi]

/-- An $n$-variable Boolean function is unate if and only if it admits a polarity vector. -/
theorem isUnate_iff_exists_hasPolarity {n : ℕ} {f : (Fin n → Bool) → Bool} :
    IsUnate f ↔ ∃ α : Fin n → Bool, HasPolarity f α := by
  classical
  refine ⟨fun hf ↦ ⟨fun i ↦ decide (IsMonoIncAt f i), fun i ↦ ?_⟩, fun ⟨_, hp⟩ ↦ hp.isUnate⟩
  by_cases hi : IsMonoIncAt f i
  · simp only [decide_eq_true hi, ↓reduceIte]; exact hi
  · simp only [decide_eq_false hi, Bool.false_eq_true, ↓reduceIte]
    exact ((isUnate_iff.mp hf) i).resolve_left hi

/-- Concatenation characterization of coordinate polarity. -/
theorem hasPolarity_concatFun_iff {n : ℕ} {g h : (Fin n → Bool) → Bool}
    {b : Bool} {α : Fin n → Bool} :
    HasPolarity (concatFun g h) (Fin.cons b α) ↔
      HasPolarity g α ∧ HasPolarity h α ∧ (if b then g ≤ h else h ≤ g) := by
  simp only [hasPolarity_iff]; constructor
  · intro hp
    have hsub (i : Fin n) : (if α i then IsMonoIncAt g i else IsMonoDecAt g i) ∧
        (if α i then IsMonoIncAt h i else IsMonoDecAt h i) := by
      have hi := hp i.succ; cases hα : α i <;>
        simp only [Fin.cons_succ, hα, Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;>
        [exact isMonoDecAt_concatFun_succ_iff.mp hi; exact isMonoIncAt_concatFun_succ_iff.mp hi]
    refine ⟨fun i ↦ (hsub i).1, fun i ↦ (hsub i).2, ?_⟩
    have h0 := hp 0; cases b <;>
      simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte] at h0 ⊢ <;>
      [exact isMonoDecAt_concatFun_zero_iff.mp h0; exact isMonoIncAt_concatFun_zero_iff.mp h0]
  · intro ⟨hg, hh, hord⟩ j; refine Fin.cases ?_ (fun i ↦ ?_) j
    · cases b <;> simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte] at hord ⊢ <;>
        [exact isMonoDecAt_concatFun_zero_iff.mpr hord;
         exact isMonoIncAt_concatFun_zero_iff.mpr hord]
    · have hgi := hg i; have hhi := hh i; cases hα : α i <;>
        simp only [Fin.cons_succ, hα, Bool.false_eq_true, ↓reduceIte] at hgi hhi ⊢ <;>
        [exact isMonoDecAt_concatFun_succ_iff.mpr ⟨hgi, hhi⟩;
         exact isMonoIncAt_concatFun_succ_iff.mpr ⟨hgi, hhi⟩]

/-- `HasPolarity f α` iff shifting inputs by $\overline{\alpha}$ yields a monotone function. -/
theorem hasPolarity_iff_monotone_xorShift {n : ℕ} {f : (Fin n → Bool) → Bool}
    {α : Fin n → Bool} : HasPolarity f α ↔ Monotone (xorShift (fun i ↦ !(α i)) f) := by
  rw [hasPolarity_iff, monotone_iff_forall_isMonoIncAt]; refine forall_congr' fun i ↦ ?_
  have hupd (x : Fin n → Bool) (b : Bool) : (fun j ↦ xor (Function.update x i b j) (!(α j))) =
      Function.update (fun j ↦ xor (x j) (!(α j))) i (xor b (!(α i))) := by
    ext j; by_cases hj : j = i <;> [subst hj; simp [hj]]; simp
  have hupd_inv (y : Fin n → Bool) (b : Bool) :
      (fun j ↦ xor (Function.update (fun k ↦ xor (y k) (!(α k))) i b j) (!(α j))) =
        Function.update y i (xor b (!(α i))) := by
    rw [hupd]; ext j; by_cases hj : j = i <;> simp [hj]
  rw [isMonoIncAt_iff, isMonoDecAt_iff, isMonoIncAt_iff]
  cases hα : α i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    (refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩ <;>
      [simpa only [xorShift_apply, hupd, hα, Bool.not_false, Bool.xor_true, Bool.not_true,
        Bool.xor_false] using h (fun j ↦ xor (x j) (!(α j)));
       simpa only [xorShift_apply, hupd_inv, hα, Bool.not_false, Bool.xor_true, Bool.not_true,
        Bool.xor_false] using h (fun j ↦ xor (y j) (!(α j)))])

/-- Pair-combination step for the polarity-vector recursive unate generator. -/
noncomputable def genUnatePairStep {n : ℕ} (p q : ((Fin n → Bool) → Bool) × (Fin n → Bool)) :
    List (((Fin (n + 1) → Bool) → Bool) × (Fin (n + 1) → Bool)) := by
  classical
  exact if p.2 = q.2 then (if p.1 ≤ q.1 then [(concatFun p.1 q.1, Fin.cons true p.2)] else []) ++
    (if q.1 ≤ p.1 then [(concatFun p.1 q.1, Fin.cons false p.2)] else []) else []

/-- Complete recursive polarity-vector unate generator producing all valid `(f, α)` pairs. -/
noncomputable def genUnatePairs : (n : ℕ) → List (((Fin n → Bool) → Bool) × (Fin n → Bool))
  | 0 => [(fun _ ↦ false, Fin.elim0), (fun _ ↦ true, Fin.elim0)]
  | n + 1 =>
    let prev := genUnatePairs n; prev.flatMap fun p ↦ prev.flatMap fun q ↦ genUnatePairStep p q

/-- List of all $n$-variable unate Boolean functions emitted by `genUnatePairs n`. -/
noncomputable def genUnate (n : ℕ) : List ((Fin n → Bool) → Bool) :=
  (genUnatePairs n).map Prod.fst

lemma genUnate_def (n : ℕ) : genUnate n = (genUnatePairs n).map Prod.fst := by rfl

/-- List of all $n$-variable balanced unate Boolean functions obtained by filtering `genUnate n`.
-/
noncomputable def genBalancedUnate (n : ℕ) : List ((Fin n → Bool) → Bool) := by
  classical exact (genUnate n).filter (fun f ↦ decide (IsBalanced f))

lemma genBalancedUnate_def (n : ℕ) : genBalancedUnate n = by
    classical exact (genUnate n).filter (fun f ↦ decide (IsBalanced f)) := by rfl

private lemma mem_genUnatePairStep_iff {n : ℕ}
    {p q : ((Fin n → Bool) → Bool) × (Fin n → Bool)}
    {r : ((Fin (n + 1) → Bool) → Bool) × (Fin (n + 1) → Bool)} :
    r ∈ genUnatePairStep p q ↔ p.2 = q.2 ∧
      ((p.1 ≤ q.1 ∧ r = (concatFun p.1 q.1, Fin.cons true p.2)) ∨
       (q.1 ≤ p.1 ∧ r = (concatFun p.1 q.1, Fin.cons false p.2))) := by
  simp only [genUnatePairStep]; by_cases hα : p.2 = q.2 <;> simp [hα]

/-- Soundness of `genUnatePairs`: every `(f, α) ∈ genUnatePairs n` satisfies `HasPolarity f α`. -/
theorem hasPolarity_of_mem_genUnatePairs {n : ℕ} {f : (Fin n → Bool) → Bool} {α : Fin n → Bool}
    (hmem : (f, α) ∈ genUnatePairs n) : HasPolarity f α := by
  induction n with
  | zero => exact hasPolarity_zero f α
  | succ n ih =>
    rcases List.mem_flatMap.mp hmem with ⟨⟨g, αg⟩, hg, hq⟩
    rcases List.mem_flatMap.mp hq with ⟨⟨h, αh⟩, hh, hr⟩
    obtain ⟨hα, ⟨hgh, hEq⟩ | ⟨hhg, hEq⟩⟩ := mem_genUnatePairStep_iff.mp hr <;>
      (subst hα; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩;
        exact hasPolarity_concatFun_iff.mpr ⟨ih hg, ih hh, by simpa using ‹_›⟩)

/-- Completeness of `genUnatePairs`: every `(f, α)` with `HasPolarity f α` is in
`genUnatePairs n`. -/
theorem mem_genUnatePairs_of_hasPolarity {n : ℕ} {f : (Fin n → Bool) → Bool} {α : Fin n → Bool}
    (hp : HasPolarity f α) : (f, α) ∈ genUnatePairs n := by
  induction n with
  | zero =>
    have hα : α = Fin.elim0 := funext fun i ↦ i.elim0; subst hα
    rcases show f = (fun _ ↦ false) ∨ f = (fun _ ↦ true) from by
      cases hval : f Fin.elim0 <;> [left; right] <;>
        (ext x; rw [Subsingleton.elim x Fin.elim0, hval]) with rfl | rfl <;> simp [genUnatePairs]
  | succ n ih =>
    rw [← concatFun_eta f, ← Fin.cons_self_tail α] at hp ⊢
    obtain ⟨hg, hh, hord⟩ := hasPolarity_concatFun_iff.mp hp
    refine List.mem_flatMap.mpr ⟨(_, Fin.tail α), ih hg, List.mem_flatMap.mpr ⟨(_, Fin.tail α),
      ih hh, mem_genUnatePairStep_iff.mpr ⟨rfl, ?_⟩⟩⟩
    cases h0 : α 0 <;> simp only [h0, Bool.false_eq_true, ↓reduceIte] at hord ⊢
    exacts [Or.inr ⟨hord, trivial⟩, Or.inl ⟨hord, trivial⟩]

/-- Exact soundness and completeness of `genUnatePairs n`. -/
@[simp] theorem mem_genUnatePairs_iff_hasPolarity {n : ℕ} {f : (Fin n → Bool) → Bool}
    {α : Fin n → Bool} : (f, α) ∈ genUnatePairs n ↔ HasPolarity f α :=
  ⟨hasPolarity_of_mem_genUnatePairs, mem_genUnatePairs_of_hasPolarity⟩

/-- Exact characterization of `genUnate n`: `IsUnate f` if and only if `f ∈ genUnate n`. -/
theorem isUnate_iff_mem_genUnate {n : ℕ} {f : (Fin n → Bool) → Bool} :
    IsUnate f ↔ f ∈ genUnate n := by
  rw [isUnate_iff_exists_hasPolarity, genUnate_def, List.mem_map]
  refine ⟨fun ⟨α, hα⟩ ↦ ⟨(f, α), mem_genUnatePairs_of_hasPolarity hα, rfl⟩,
    fun ⟨⟨g, α⟩, hg, heq⟩ ↦ ⟨α, heq ▸ hasPolarity_of_mem_genUnatePairs hg⟩⟩

/-- Membership in `genUnate n` characterizes unate Boolean functions. -/
@[simp] theorem mem_genUnate_iff {n : ℕ} {f : (Fin n → Bool) → Bool} :
    f ∈ genUnate n ↔ IsUnate f := isUnate_iff_mem_genUnate.symm

/-- Exact characterization of `genBalancedUnate n`. -/
@[simp] theorem mem_genBalancedUnate_iff {n : ℕ} {f : (Fin n → Bool) → Bool} :
    f ∈ genBalancedUnate n ↔ IsBalanced f ∧ IsUnate f := by
  classical
  rw [genBalancedUnate_def, List.mem_filter, mem_genUnate_iff, decide_eq_true_eq, and_comm]

/-! ### Part B (Bridge & Counts): Equivalence Filtering and Small-$n$ Tables 6 and 7 -/

private lemma comap_varsSetoid_sound {n : ℕ} {p : ((Fin n → Bool) → Bool) → Prop}
    {a b : {f // p f}} (h : VarsEquiv a.1 b.1) :
    @Quotient.mk _ ((varsSetoid n).comap (Subtype.val : {f // p f} → _)) a =
      @Quotient.mk _ ((varsSetoid n).comap (Subtype.val : {f // p f} → _)) b :=
  Quotient.sound (varsSetoid_r_iff.mpr h)

/-- Filtering `genUnate n` via `filterEquivReps` computes `equivCountU n`. -/
theorem filterEquivReps_genUnate_length (n : ℕ) :
    (filterEquivReps (genUnate n)).length = equivCountU n := by
  rw [equivCountU_def]; exact filterEquivReps_length_eq_equivPropCount
    fun f ↦ (isUnate_iff_mem_genUnate.symm).trans mem_propUnate_iff.symm

/-- Filtering `genBalancedUnate n` via `filterEquivReps` computes `equivCountBU n`. -/
theorem filterEquivReps_genBalancedUnate_length (n : ℕ) :
    (filterEquivReps (genBalancedUnate n)).length = equivCountBU n := by
  rw [equivCountBU_def]; exact filterEquivReps_length_eq_equivPropCount
    fun f ↦ mem_genBalancedUnate_iff.trans mem_propBalancedUnate_iff.symm

/-- Difference identity recovering `ndEquivCountU (n + 1)` from filtered `genUnate` counts. -/
theorem ndEquivCountU_succ_eq_sub_filterEquivReps (n : ℕ) : ndEquivCountU (n + 1) =
    (filterEquivReps (genUnate (n + 1))).length - (filterEquivReps (genUnate n)).length := by
  rw [filterEquivReps_genUnate_length, filterEquivReps_genUnate_length,
    ndEquivCountU_def, equivCountU_def, equivCountU_def]
  exact ndEquivPropCount_succ isDummyInvariant_propUnate isPermClosed_propUnate n

/-- Difference identity recovering `ndEquivCountBU (n + 1)` from filtered `genBalancedUnate`
counts. -/
theorem ndEquivCountBU_succ_eq_sub_filterEquivReps (n : ℕ) : ndEquivCountBU (n + 1) =
    (filterEquivReps (genBalancedUnate (n + 1))).length -
      (filterEquivReps (genBalancedUnate n)).length := by
  rw [filterEquivReps_genBalancedUnate_length, filterEquivReps_genBalancedUnate_length,
    ndEquivCountBU_def, equivCountBU_def, equivCountBU_def]
  exact ndEquivPropCount_succ isDummyInvariant_propBalancedUnate isPermClosed_propBalancedUnate n

private lemma fin1_nd_cases {f : (Fin 1 → Bool) → Bool} (hnd : IsNonDegenerate f) :
    f = (fun x ↦ x 0) ∨ f = (fun x ↦ !(x 0)) := by
  rw [isNonDegenerate_def] at hnd
  obtain ⟨α, hα⟩ := mem_pivotalCoords_iff.mp (isNonDegenerateAt_iff_mem_pivotalCoords.mp (hnd 0))
  have hup (b : Bool) : Function.update α 0 b = fun _ ↦ b := by ext i; fin_cases i; simp
  rw [hup true, hup false] at hα
  cases hf0 : f (fun _ ↦ false) <;> cases hf1 : f (fun _ ↦ true) <;>
    [exact absurd (hf0.trans hf1.symm) hα.symm; left; right;
     exact absurd (hf0.trans hf1.symm) hα.symm] <;>
    (ext x; rw [show x = fun _ ↦ x 0 from funext fun i ↦ by fin_cases i; rfl]
     cases x 0 <;> simp [hf0, hf1])

private lemma ndEquivCountU_one_eq : ndEquivCountU 1 = 2 := by
  have hnd (b : Bool) : IsNonDegenerate (fun x : Fin 1 → Bool ↦ if b then x 0 else !(x 0)) := by
    rw [isNonDegenerate_def]; intro i
    rw [isNonDegenerateAt_iff_mem_pivotalCoords, mem_pivotalCoords_iff]; fin_cases i
    cases b <;> decide
  have hu (b : Bool) : (fun x : Fin 1 → Bool ↦ if b then x 0 else !(x 0)) ∈ propUnate 1 := by
    rw [mem_propUnate_iff, isUnate_iff]; intro i; fin_cases i
    cases b <;> [exact Or.inr (isMonoDecAt_iff.mpr fun _ ↦ by simp);
      exact Or.inl (isMonoIncAt_iff.mpr fun _ ↦ by simp)]
  have heq : Quotient ((varsSetoid 1).comap
        (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propUnate 1} → _)) ≃ Bool :=
    { toFun := Quotient.lift (fun f ↦ f.1 (fun _ ↦ true)) fun a b h ↦ by
        change (varsSetoid 1).r a.1 b.1 at h; rw [varsSetoid_r_iff, varsEquiv_def] at h
        rcases h with ⟨π, hπ⟩
        rw [show π = Equiv.refl (Fin 1) from Subsingleton.elim _ _, permVars_refl] at hπ; rw [hπ]
      invFun := fun b ↦ ⟦⟨_, hnd b, hu b⟩⟧
      left_inv := Quotient.ind fun ⟨f, hndf, _⟩ ↦ by
        rw [Quotient.lift_mk]; apply comap_varsSetoid_sound; rw [varsEquiv_def]
        refine ⟨Equiv.refl _, ?_⟩
        rcases fin1_nd_cases hndf with rfl | rfl <;> (ext x; simp [permVars_apply])
      right_inv := fun b ↦ by cases b <;> rfl }
  rw [ndEquivCountU_def, ndEquivPropCount_def, Nat.card_congr heq, Nat.card_eq_fintype_card,
    Fintype.card_bool]

private lemma ndEquivCountBU_zero_eq : ndEquivCountBU 0 = 0 := by
  have hempty : IsEmpty (Quotient ((varsSetoid 0).comap
      (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propBalancedUnate 0} → _))) :=
    ⟨Quotient.ind fun ⟨f, _, hf⟩ ↦ not_isBalanced_zero f (mem_propBalancedUnate_iff.mp hf).1⟩
  rw [ndEquivCountBU_def, ndEquivPropCount_def]; exact Nat.card_eq_zero.mpr (Or.inl hempty)

private lemma ndEquivCountBU_one_eq : ndEquivCountBU 1 = 2 := by
  have h1 (f : (Fin 1 → Bool) → Bool) : (IsNonDegenerate f ∧ f ∈ propBalancedUnate 1) ↔
      (IsNonDegenerate f ∧ f ∈ propUnate 1) :=
    ⟨fun ⟨hnd, hbu⟩ ↦ ⟨hnd, mem_propUnate_iff.mpr (mem_propBalancedUnate_iff.mp hbu).2⟩,
     fun ⟨hnd, hu⟩ ↦ ⟨hnd, mem_propBalancedUnate_iff.mpr ⟨by
       rcases fin1_nd_cases hnd with rfl | rfl <;>
         (rw [isBalanced_iff_two_mul_wt, wt_def, boolSupport_def]; decide),
       mem_propUnate_iff.mp hu⟩⟩⟩
  let qEquiv : Quotient ((varsSetoid 1).comap
        (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propBalancedUnate 1} → _)) ≃
      Quotient ((varsSetoid 1).comap
        (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propUnate 1} → _)) :=
    Quotient.congr { toFun := fun f ↦ ⟨f.1, (h1 f.1).mp f.2⟩
                     invFun := fun f ↦ ⟨f.1, (h1 f.1).mpr f.2⟩
                     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } fun _ _ ↦ Iff.rfl
  rw [ndEquivCountBU_def, ndEquivPropCount_def, Nat.card_congr qEquiv,
    ← ndEquivPropCount_def, ← ndEquivCountU_def, ndEquivCountU_one_eq]

private lemma ndEquivCountBU_two_eq : ndEquivCountBU 2 = 0 := by
  have hempty : IsEmpty (Quotient ((varsSetoid 2).comap
      (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propBalancedMonotone 2} → _))) :=
    ⟨Quotient.ind fun ⟨f, hnd, hbm⟩ ↦ by
      have hc := ndCountBM_two; rw [ndCountBM_def, ndPropCount_def, Nat.card_eq_zero] at hc
      exact (hc.resolve_right fun hinf ↦
        (not_finite_iff_infinite.mpr hinf) inferInstance).false ⟨f, hnd, hbm⟩⟩
  have hbm2 : ndEquivCountBM 2 = 0 := by
    rw [ndEquivCountBM_def, ndEquivPropCount_def]; exact Nat.card_eq_zero.mpr (Or.inl hempty)
  have hle := ndEquivCountBU_le 2; rw [hbm2, mul_zero] at hle; omega

private lemma fin2_nd_mono_eq {m : (Fin 2 → Bool) → Bool} (hnd : IsNonDegenerate m)
    (hm : Monotone m) : m = (fun x ↦ x 0 && x 1) ∨ m = (fun x ↦ x 0 || x 1) := by
  rw [isNonDegenerate_def] at hnd
  have hx_eq (x : Fin 2 → Bool) : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  have hnot_const (b : Bool) (hb : ∀ x, m x = b) : False := by
    obtain ⟨_, hα⟩ :=
      mem_pivotalCoords_iff.mp (isNonDegenerateAt_iff_mem_pivotalCoords.mp (hnd 0))
    simp [hb] at hα
  have hm00 : m ![false, false] = false := by
    by_contra ht; apply hnot_const true; intro x
    have hle := @hm ![false, false] x fun i ↦ by fin_cases i <;> exact Bool.false_le _
    rw [Bool.eq_true_of_not_eq_false ht] at hle
    cases hmx : m x <;> [exact absurd (hmx ▸ hle) (by decide); rfl]
  have hm11 : m ![true, true] = true := by
    by_contra hf; apply hnot_const false; intro x
    have hle := @hm x ![true, true] fun i ↦ by fin_cases i <;> exact Bool.le_true _
    rw [Bool.eq_false_of_not_eq_true hf] at hle
    cases hmx : m x <;> [rfl; exact absurd (hmx ▸ hle) (by decide)]
  have hdep (i c : Fin 2) (hci : c ≠ i) (hc : ∀ x, m x = x c) : False := by
    obtain ⟨_, hα⟩ :=
      mem_pivotalCoords_iff.mp (isNonDegenerateAt_iff_mem_pivotalCoords.mp (hnd i))
    simp [hc, Function.update_of_ne hci] at hα
  have hmid : m ![false, true] = m ![true, false] := by
    by_contra hne; cases h01 : m ![false, true] <;> cases h10 : m ![true, false]
    · exact hne (h01.trans h10.symm)
    · exact hdep 1 0 (by decide) fun x ↦ by
        rw [hx_eq x]; cases x 0 <;> cases x 1 <;> simp [hm00, h01, h10, hm11]
    · exact hdep 0 1 (by decide) fun x ↦ by
        rw [hx_eq x]; cases x 0 <;> cases x 1 <;> simp [hm00, h01, h10, hm11]
    · exact hne (h01.trans h10.symm)
  cases hval : m ![false, true] <;> [left; right] <;>
    (ext x; rw [hx_eq x]; cases x 0 <;> cases x 1 <;> simp [hm00, hm11, hmid.symm, hval])

private def ndU2Inv (f : (Fin 2 → Bool) → Bool) : Bool × Fin 3 :=
  let b := decide (wt f = 3)
  (b, if f (fun _ ↦ false) = !b then 0 else if f (fun _ ↦ true) = !b then 1 else 2)

private lemma ndU2Inv_permVars (π : Equiv.Perm (Fin 2)) (f : (Fin 2 → Bool) → Bool) :
    ndU2Inv (permVars π f) = ndU2Inv f := by
  simp [ndU2Inv, wt_permVars, permVars_apply, Function.comp_def]

private lemma ndEquivCountU_two_eq : ndEquivCountU 2 = 6 := by
  let base (b : Bool) (x : Fin 2 → Bool) : Bool := if b then x 0 || x 1 else x 0 && x 1
  let shift : Bool → Fin 3 → Fin 2 → Bool
    | false => ![ ![true, true], ![false, false], ![true, false] ]
    | true => ![ ![false, false], ![true, true], ![true, false] ]
  let rep (p : Bool × Fin 3) : (Fin 2 → Bool) → Bool := xorShift (shift p.1 p.2) (base p.1)
  have hbase_nd (b : Bool) : IsNonDegenerate (base b) := by
    rw [isNonDegenerate_def]; intro i
    rw [isNonDegenerateAt_iff_mem_pivotalCoords, mem_pivotalCoords_iff]
    revert i; cases b <;> decide
  have hbase_u (b : Bool) : IsUnate (base b) := IsUnate.of_monotone fun x y hxy ↦ by
    revert x y hxy; cases b <;> decide
  have hrep_inv (p : Bool × Fin 3) : ndU2Inv (rep p) = p := by
    rcases p with ⟨b, k⟩; dsimp only [rep]
    have hwt : wt (xorShift (shift b k) (base b)) = if b then 3 else 1 := by
      rw [wt_xorShift, wt_def, boolSupport_def]; cases b <;> decide
    rw [ndU2Inv, hwt]; cases b <;> fin_cases k <;> simp [shift, base, xorShift_apply]
  let toQ : Bool × Fin 3 → Quotient ((varsSetoid 2).comap
      (Subtype.val : {f // IsNonDegenerate f ∧ f ∈ propUnate 2} → _)) := fun p ↦
    ⟦⟨rep p, (isNonDegenerate_xorShift_iff _).mpr (hbase_nd p.1),
      mem_propUnate_iff.mpr ((isUnate_xorShift_iff _).mpr (hbase_u p.1))⟩⟧
  have hrep_inj : Function.Injective toQ := by
    intro p q hpq; have hve := Quotient.exact hpq
    have hve' : VarsEquiv (rep p) (rep q) := varsSetoid_r_iff.mp hve
    rw [varsEquiv_def] at hve'; rcases hve' with ⟨π, hπ⟩
    have hinv := congrArg ndU2Inv hπ
    rw [ndU2Inv_permVars, hrep_inv, hrep_inv] at hinv; exact hinv
  have hrep_surj : Function.Surjective toQ := by
    refine Quotient.ind fun ⟨f, hnd, hu⟩ ↦ ?_
    obtain ⟨α, hp⟩ := isUnate_iff_exists_hasPolarity.mp (mem_propUnate_iff.mp hu)
    let β : Fin 2 → Bool := fun i ↦ !(α i)
    have hmono := fin2_nd_mono_eq ((isNonDegenerate_xorShift_iff β).mpr hnd)
      (hasPolarity_iff_monotone_xorShift.mp hp)
    obtain ⟨b, rfl⟩ : ∃ b : Bool, f = xorShift β (base b) := by
      rcases hmono with hand | hor
      · exact ⟨false, (xorShift_xorShift_self β f).symm.trans (congrArg (xorShift β) hand)⟩
      · exact ⟨true, (xorShift_xorShift_self β f).symm.trans (congrArg (xorShift β) hor)⟩
    have hβ : β = ![β 0, β 1] := by ext i; fin_cases i <;> rfl
    have ⟨k, hk⟩ : ∃ k : Fin 3, VarsEquiv (rep (b, k)) (xorShift β (base b)) := by
      simp only [varsEquiv_def]; cases h0 : β 0 <;> cases h1 : β 1 <;> rw [h0, h1] at hβ
      · exact ⟨if b then 0 else 1, Equiv.refl _, by cases b <;> simp [rep, shift, hβ]⟩
      · exact ⟨2, Equiv.swap 0 1, by ext x; cases b <;>
          simp [rep, shift, base, hβ, permVars_apply, xorShift_apply,
            Bool.and_comm, Bool.or_comm]⟩
      · exact ⟨2, Equiv.refl _, by cases b <;> simp [rep, shift, hβ]⟩
      · exact ⟨if b then 1 else 0, Equiv.refl _, by cases b <;> simp [rep, shift, hβ]⟩
    exact ⟨(b, k), comap_varsSetoid_sound hk⟩
  rw [ndEquivCountU_def, ndEquivPropCount_def,
    Nat.card_congr (Equiv.ofBijective toQ ⟨hrep_inj, hrep_surj⟩).symm,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

/-- Small-$n$ equivalence-class counts ($n \in \{0, 1, 2\}$) for unate and balanced-unate
functions, together with filtered `genUnate` and `genBalancedUnate` list lengths. -/
theorem unate_equiv_small_counts :
    equivCountU 0 = 2 ∧ ndEquivCountU 0 = 2 ∧ equivCountU 1 = 4 ∧ ndEquivCountU 1 = 2 ∧
    equivCountU 2 = 10 ∧ ndEquivCountU 2 = 6 ∧
    equivCountBU 0 = 0 ∧ ndEquivCountBU 0 = 0 ∧ equivCountBU 1 = 2 ∧ ndEquivCountBU 1 = 2 ∧
    equivCountBU 2 = 2 ∧ ndEquivCountBU 2 = 0 ∧
    (filterEquivReps (genUnate 0)).length = 2 ∧ (filterEquivReps (genUnate 1)).length = 4 ∧
    (filterEquivReps (genUnate 2)).length = 10 ∧
    (filterEquivReps (genBalancedUnate 0)).length = 0 ∧
    (filterEquivReps (genBalancedUnate 1)).length = 2 ∧
    (filterEquivReps (genBalancedUnate 2)).length = 2 := by
  simp only [filterEquivReps_genUnate_length, filterEquivReps_genBalancedUnate_length,
    equivCountU_eq_sum, equivCountBU_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, ndEquivCountU_zero, ndEquivCountU_one_eq, ndEquivCountU_two_eq,
    ndEquivCountBU_zero_eq, ndEquivCountBU_one_eq, ndEquivCountBU_two_eq]
  decide

end Papers.arxiv_2304_14069
