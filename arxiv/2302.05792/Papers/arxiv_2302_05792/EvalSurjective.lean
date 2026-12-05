module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin E. Bidlingmaier, "An Evaluation
   Algorithm for Datalog with Equality", arXiv:2302.05792, https://arxiv.org/abs/2302.05792.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2302_05792.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Order.WellFounded

/-!
# Surjective Termination and Equality-Free Datalog Specialization

Formalizes the guaranteed termination theorem for surjective RHL theories (Section 2.3,
`main.tex:369`) and the specialization of naive RHL evaluation to equality-free naive Datalog
(Section 2.1, `main.tex:210-268`) from Martin E. Bidlingmaier, *An Evaluation Algorithm for
Datalog with Equality* (`arXiv:2302.05792`).

## Main definitions

* `Papers.arxiv_2302_05792.totalNumClasses`, `maxRelTuples`, `missingTuples`: lexicographic
  termination measure for surjective RHL evaluation.

## Main results

* `naiveRHL_surjective_terminates`: naive RHL evaluation always terminates on finite well-formed
  structures when all sequents are surjective (`main.tex:369`).
* `naiveRHLStep_surjective_equalityFree_uf`: for surjective equality-free theories, union-find
  structures remain unchanged, recovering naive Datalog evaluation (`main.tex:210-268`).
-/

public section

namespace Papers.arxiv_2302_05792

/-! ### Guaranteed termination for surjective RHL theories (`main.tex:369`) -/

/-- Total number of equivalence classes across all sorts. -/
def totalNumClasses {sig : RHLSignature.{0, 0}} (st : FinRHLState sig)
    [Fintype sig.Sorts] : ℕ :=
  ∑ s : sig.Sorts, ufNumClasses (st.uf s)

/-- Maximum possible number of canonical tuples in relation `r` given current sort sizes. -/
def maxRelTuples {sig : RHLSignature.{0, 0}} (st : FinRHLState sig) (r : sig.Rels) : ℕ :=
  ∏ i : Fin (sig.arity r).length, (st.uf (sig.arity r)[i]).size

/-- Number of missing tuples across all relations (bounded above by `∑ r, maxRelTuples st r`). -/
def missingTuples {sig : RHLSignature.{0, 0}} (st : FinRHLState sig) [Fintype sig.Rels] : ℕ :=
  ∑ r : sig.Rels, (maxRelTuples st r - (st.normalize.rels r).card)

private theorem pushFreshVars_zero {sig : RHLSignature.{0, 0}} [DecidableEq sig.Sorts]
    (uf : sig.Sorts → Batteries.UnionFind) {n : ℕ} (hn : n = 0)
    (extSort : Fin n → sig.Sorts) :
    (pushFreshVars uf n extSort).1 = uf := by
  subst hn
  rfl

private theorem rels_card_le_maxRelTuples {sig : RHLSignature.{0, 0}}
    {st : FinRHLState sig} (hwf : st.WellFormed) (r : sig.Rels) :
    (st.normalize.rels r).card ≤ maxRelTuples st r := by
  have hc := (FinRHLState.isCanonical_iff _).mp (FinRHLState.normalize_isCanonical hwf)
  have hwf' := (FinRHLState.wellFormed_iff _).mp hc.1
  have hsub : st.normalize.rels r ⊆
      Fintype.piFinset (fun i : Fin (sig.arity r).length ↦
        Finset.range (st.uf (sig.arity r)[i]).size) := by
    intro t ht
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    exact hwf' r t ht i
  calc (st.normalize.rels r).card
      ≤ (Fintype.piFinset (fun i : Fin (sig.arity r).length ↦
          Finset.range (st.uf (sig.arity r)[i]).size)).card := Finset.card_le_card hsub
    _ = ∏ i : Fin (sig.arity r).length, (Finset.range (st.uf (sig.arity r)[i]).size).card :=
        Fintype.card_piFinset _
    _ = maxRelTuples st r := by simp [maxRelTuples]

private theorem applyConclusionMatch_surj_progress {sig : RHLSignature.{0, 0}}
    [DecidableEq sig.Sorts] [DecidableEq sig.Rels] [Fintype sig.Sorts] [Fintype sig.Rels]
    (st : FinRHLState sig) (hwf : st.WellFormed) (seq : RHLSequent sig)
    (hsurj : seq.IsSurjective) (ρ : Fin seq.nPrem → ℕ)
    (hρb : ∀ v, ρ v < (st.uf (seq.premSort v)).size) :
    (∀ s, ((applyConclusionMatch st seq ρ).1.uf s).size = (st.uf s).size) ∧
    (∀ s, ufNumClasses ((applyConclusionMatch st seq ρ).1.uf s) ≤ ufNumClasses (st.uf s)) ∧
    ((applyConclusionMatch st seq ρ).2 = true →
      totalNumClasses (applyConclusionMatch st seq ρ).1 < totalNumClasses st ∨
      (totalNumClasses (applyConclusionMatch st seq ρ).1 = totalNumClasses st ∧
        missingTuples (applyConclusionMatch st seq ρ).1 < missingTuples st)) := by
  classical
  have hzero : seq.nExt = 0 := (RHLSequent.isSurjective_iff seq).mp hsurj
  by_cases hex : HasCanonExtension st seq ρ
  · rw [applyConclusionMatch_of_hasCanonExtension hex]
    simp
  · rw [applyConclusionMatch_of_not_hasCanonExtension hex]
    have hp_eq : (pushFreshVars st.uf seq.nExt seq.extSort).1 = st.uf :=
      pushFreshVars_zero st.uf hzero seq.extSort
    set st₁ : FinRHLState sig := { st with uf := (pushFreshVars st.uf seq.nExt seq.extSort).1 }
    have hst₁_eq : st₁ = st := by cases st; simp [st₁, hp_eq]
    have hassign : ∀ x, Sum.elim ρ (pushFreshVars st.uf seq.nExt seq.extSort).2 x <
        (st₁.uf (Sum.elim seq.premSort seq.extSort x)).size := by
      intro x; cases x with
      | inl v =>
        change ρ v < ((pushFreshVars st.uf seq.nExt seq.extSort).1 (seq.premSort v)).size
        rw [hp_eq]
        exact hρb v
      | inr w => exact Fin.elim0 (hzero ▸ w)
    have hspec := applyConclusionAtoms_spec st₁ (hst₁_eq ▸ hwf)
      (Sum.elim ρ (pushFreshVars st.uf seq.nExt seq.extSort).2) hassign seq.conclusion
    set st' := applyConclusionAtoms st₁
      (Sum.elim ρ (pushFreshVars st.uf seq.nExt seq.extSort).2) seq.conclusion
    have hsz : ∀ s, (st'.uf s).size = (st.uf s).size := fun s ↦ by
      rw [hspec.2.2.1 s, hst₁_eq]
    have hcls : ∀ s, ufNumClasses (st'.uf s) ≤ ufNumClasses (st.uf s) := fun s ↦ by
      rw [← hst₁_eq]; exact hspec.2.2.2.1 s
    refine ⟨hsz, hcls, fun _ ↦ ?_⟩
    by_cases hlt : totalNumClasses st' < totalNumClasses st
    · exact .inl hlt
    · have heq_cls : totalNumClasses st' = totalNumClasses st :=
        Nat.le_antisymm (Finset.sum_le_sum fun s _ ↦ hcls s) (Nat.not_lt.mp hlt)
      have heq_each : ∀ s, ufNumClasses (st'.uf s) = ufNumClasses (st.uf s) := by
        intro s
        by_contra hne
        have hlt_s : ufNumClasses (st'.uf s) < ufNumClasses (st.uf s) :=
          Nat.lt_of_le_of_ne (hcls s) hne
        have hsum_lt : totalNumClasses st' < totalNumClasses st :=
          Finset.sum_lt_sum (fun s' _ ↦ hcls s') ⟨s, Finset.mem_univ s, hlt_s⟩
        exact Nat.lt_irrefl _ (heq_cls ▸ hsum_lt)
      -- Since no class merged, `st'.uf` has the same equivalence relation as `st.uf`.
      have hequiv_eq : ∀ s a b, a < (st.uf s).size → b < (st.uf s).size →
          ((st'.uf s).Equiv a b ↔ (st.uf s).Equiv a b) := by
        intro s a b ha hb
        constructor
        · intro hab
          by_contra hne
          have hcontra : ufNumClasses (st'.uf s) < ufNumClasses (st.uf s) := by
            have hsurj_map : ∀ r ∈ ufRoots (st'.uf s),
                ∃ r₀ ∈ ufRoots (st.uf s), (st'.uf s).rootD r₀ = r := by
              intro r hr
              have hrlt : r < (st.uf s).size := by rw [← hsz s]; exact (mem_ufRoots.mp hr).1
              refine ⟨(st.uf s).rootD r,
                mem_ufRoots.mpr ⟨Batteries.UnionFind.rootD_lt.mpr hrlt,
                  Batteries.UnionFind.rootD_rootD⟩, ?_⟩
              have hev_s := hspec.2.1.equiv_mono s ((st.uf s).rootD r) r
                (by rw [hst₁_eq]; exact Batteries.UnionFind.equiv_rootD)
              exact Eq.trans hev_s (mem_ufRoots.mp hr).2
            have hle_img : (ufRoots (st'.uf s)).card ≤
                ((ufRoots (st.uf s)).image (fun r₀ ↦ (st'.uf s).rootD r₀)).card := by
              apply Finset.card_le_card
              intro r hr
              obtain ⟨r₀, hr₀, hreq⟩ := hsurj_map r hr
              exact Finset.mem_image.mpr ⟨r₀, hr₀, hreq⟩
            have hra : (st.uf s).rootD a ∈ ufRoots (st.uf s) :=
              mem_ufRoots.mpr ⟨Batteries.UnionFind.rootD_lt.mpr ha, Batteries.UnionFind.rootD_rootD⟩
            have hrb : (st.uf s).rootD b ∈ ufRoots (st.uf s) :=
              mem_ufRoots.mpr ⟨Batteries.UnionFind.rootD_lt.mpr hb, Batteries.UnionFind.rootD_rootD⟩
            have heq_img : (st'.uf s).rootD ((st.uf s).rootD a) =
                (st'.uf s).rootD ((st.uf s).rootD b) := by
              have h1 := hspec.2.1.equiv_mono s ((st.uf s).rootD a) a
                (by rw [hst₁_eq]; exact Batteries.UnionFind.equiv_rootD)
              have h2 := hspec.2.1.equiv_mono s ((st.uf s).rootD b) b
                (by rw [hst₁_eq]; exact Batteries.UnionFind.equiv_rootD)
              exact h1.trans (hab.trans h2.symm)
            have herase : ((ufRoots (st.uf s)).erase ((st.uf s).rootD b)).image
                (fun r₀ ↦ (st'.uf s).rootD r₀) =
                (ufRoots (st.uf s)).image (fun r₀ ↦ (st'.uf s).rootD r₀) := by
              ext y
              simp only [Finset.mem_image, Finset.mem_erase]
              constructor
              · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
              · rintro ⟨x, hx, rfl⟩
                by_cases hxb : x = (st.uf s).rootD b
                · exact ⟨(st.uf s).rootD a, ⟨hne, hra⟩, hxb ▸ heq_img⟩
                · exact ⟨x, ⟨hxb, hx⟩, rfl⟩
            rw [ufNumClasses_eq_card_ufRoots, ufNumClasses_eq_card_ufRoots]
            calc (ufRoots (st'.uf s)).card
                ≤ ((ufRoots (st.uf s)).image (fun r₀ ↦ (st'.uf s).rootD r₀)).card := hle_img
              _ = (((ufRoots (st.uf s)).erase ((st.uf s).rootD b)).image
                    (fun r₀ ↦ (st'.uf s).rootD r₀)).card := by rw [herase]
              _ ≤ ((ufRoots (st.uf s)).erase ((st.uf s).rootD b)).card := Finset.card_image_le
              _ < (ufRoots (st.uf s)).card := Finset.card_erase_lt_of_mem hrb
          exact Nat.lt_irrefl _ (heq_each s ▸ hcontra)
        · intro hab
          exact hspec.2.1.equiv_mono s a b (by rw [hst₁_eq]; exact hab)
      have hc1 := (FinRHLState.isCanonical_iff _).mp (FinRHLState.normalize_isCanonical hwf)
      have hc1_wf := (FinRHLState.wellFormed_iff _).mp hc1.1
      have hcard_le : ∀ r, (st.normalize.rels r).card ≤ (st'.normalize.rels r).card := by
        intro r
        have hinj : Set.InjOn (FinRHLState.normTuple st'.uf r) (st.normalize.rels r) := by
          intro t₁ ht₁ t₂ ht₂ heq
          funext i
          have h1lt := hc1_wf r t₁ ht₁ i
          have h2lt := hc1_wf r t₂ ht₂ i
          have heqi : (st'.uf (sig.arity r)[i]).Equiv (t₁ i) (t₂ i) := congrFun heq i
          have heq_old := (hequiv_eq _ _ _ h1lt h2lt).mp heqi
          exact (hc1.2 r t₁ ht₁ i).symm.trans (Eq.trans heq_old (hc1.2 r t₂ ht₂ i))
        have hsub : (st.normalize.rels r).image (FinRHLState.normTuple st'.uf r) ⊆
            st'.normalize.rels r := by
          intro t ht
          rcases Finset.mem_image.mp ht with ⟨t₁, ht₁, rfl⟩
          rcases Finset.mem_image.mp ht₁ with ⟨t₀, ht₀, rfl⟩
          have hmem := hspec.2.1.rels_mono r t₀ (by rw [hst₁_eq]; exact ht₀)
          have hfun : FinRHLState.normTuple st'.uf r (FinRHLState.normTuple st.uf r t₀) =
              FinRHLState.normTuple st'.uf r t₀ := by
            funext i
            exact hspec.2.1.equiv_mono _ _ _
              (by rw [hst₁_eq]; exact Batteries.UnionFind.equiv_rootD)
          rwa [hfun]
        calc (st.normalize.rels r).card
            = ((st.normalize.rels r).image (FinRHLState.normTuple st'.uf r)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (st'.normalize.rels r).card := Finset.card_le_card hsub
      have hex_rel : ∃ r, (st.normalize.rels r).card < (st'.normalize.rels r).card := by
        have hnotall : ¬ ∀ a ∈ seq.conclusion,
            MatchesAtomNat st (Sum.elim ρ (fun w ↦ Fin.elim0 (hzero ▸ w))) a := by
          intro hall
          exact hex ((hasCanonExtension_iff _ _ _).mpr
            ⟨fun w ↦ Fin.elim0 (hzero ▸ w), fun w ↦ Fin.elim0 (hzero ▸ w), hall⟩)
        push Not at hnotall
        obtain ⟨a, ha_mem, ha_not⟩ := hnotall
        have ha_now := hspec.2.2.2.2 a ha_mem
        have hassign_eq : Sum.elim ρ (pushFreshVars st.uf seq.nExt seq.extSort).2 =
            Sum.elim ρ (fun w ↦ Fin.elim0 (hzero ▸ w)) := by
          funext x; cases x with
          | inl _ => rfl
          | inr w => exact Fin.elim0 (hzero ▸ w)
        rw [hassign_eq] at ha_now
        cases a with
        | sort v =>
          rw [matchesAtomNat_sort_iff] at ha_not
          cases v with
          | inl v' => exact False.elim (ha_not (hρb v'))
          | inr w => exact Fin.elim0 (hzero ▸ w)
        | eq u v heq =>
          rw [matchesAtomNat_eq_iff] at ha_not ha_now
          have hu : Sum.elim ρ (fun w ↦ Fin.elim0 (hzero ▸ w)) u <
              (st.uf (Sum.elim seq.premSort seq.extSort u)).size := by
            cases u with
            | inl v' => exact hρb v'
            | inr w => exact Fin.elim0 (hzero ▸ w)
          have hv : Sum.elim ρ (fun w ↦ Fin.elim0 (hzero ▸ w)) v <
              (st.uf (Sum.elim seq.premSort seq.extSort u)).size := by
            rw [heq]
            cases v with
            | inl v' => exact hρb v'
            | inr w => exact Fin.elim0 (hzero ▸ w)
          exact False.elim (ha_not ((hequiv_eq _ _ _ hu hv).mp ha_now))
        | rel r args hargs =>
          rw [matchesAtomNat_rel_iff] at ha_not ha_now
          refine ⟨r, ?_⟩
          have hinj : Set.InjOn (FinRHLState.normTuple st'.uf r) (st.normalize.rels r) := by
            intro t₁ ht₁ t₂ ht₂ heq
            funext i
            have heq_old := (hequiv_eq _ _ _ (hc1_wf r t₁ ht₁ i) (hc1_wf r t₂ ht₂ i)).mp
              (congrFun heq i)
            exact (hc1.2 r t₁ ht₁ i).symm.trans (Eq.trans heq_old (hc1.2 r t₂ ht₂ i))
          have hsub : (st.normalize.rels r).image (FinRHLState.normTuple st'.uf r) ⊆
              st'.normalize.rels r := by
            intro t ht
            rcases Finset.mem_image.mp ht with ⟨t₁, ht₁, rfl⟩
            rcases Finset.mem_image.mp ht₁ with ⟨t₀, ht₀, rfl⟩
            have hmem := hspec.2.1.rels_mono r t₀ (by rw [hst₁_eq]; exact ht₀)
            have hfun : FinRHLState.normTuple st'.uf r (FinRHLState.normTuple st.uf r t₀) =
                FinRHLState.normTuple st'.uf r t₀ := by
              funext i
              exact hspec.2.1.equiv_mono _ _ _
                (by rw [hst₁_eq]; exact Batteries.UnionFind.equiv_rootD)
            rwa [hfun]
          have hnew_notmem : FinRHLState.normTuple st'.uf r
              (fun i ↦ Sum.elim ρ (fun w ↦ Fin.elim0 (hzero ▸ w)) (args i)) ∉
              (st.normalize.rels r).image (FinRHLState.normTuple st'.uf r) := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨t₁, ht₁, heq⟩
            apply ha_not
            have hteq : FinRHLState.normTuple st.uf r
                (fun i ↦ Sum.elim ρ (fun w ↦ Fin.elim0 (hzero ▸ w)) (args i)) = t₁ := by
              funext i
              have hlt_arg : Sum.elim ρ (fun w ↦ Fin.elim0 (hzero ▸ w)) (args i) <
                  (st.uf (sig.arity r)[i]).size := by
                rw [← hargs i]
                cases args i with
                | inl v' => exact hρb v'
                | inr w => exact Fin.elim0 (hzero ▸ w)
              have heq_old := (hequiv_eq _ _ _ (hc1_wf r t₁ ht₁ i) hlt_arg).mp (congrFun heq i)
              have h2 : (st.uf (sig.arity r)[i]).rootD (t₁ i) = t₁ i := hc1.2 r t₁ ht₁ i
              exact Eq.trans heq_old.symm h2
            rwa [hteq]
          have hssub : (st.normalize.rels r).image (FinRHLState.normTuple st'.uf r) ⊂
              st'.normalize.rels r :=
            (Finset.ssubset_iff_of_subset hsub).mpr ⟨_, ha_now, hnew_notmem⟩
          calc (st.normalize.rels r).card
              = ((st.normalize.rels r).image (FinRHLState.normTuple st'.uf r)).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ < (st'.normalize.rels r).card := Finset.card_lt_card hssub
      refine .inr ⟨heq_cls, ?_⟩
      have hmax_eq : ∀ r, maxRelTuples st' r = maxRelTuples st r := fun r ↦ by
        simp only [maxRelTuples, hsz]
      obtain ⟨r₀, hr₀⟩ := hex_rel
      refine Finset.sum_lt_sum (fun r _ ↦ ?_) ⟨r₀, Finset.mem_univ r₀, ?_⟩
      · rw [hmax_eq r]; exact Nat.sub_le_sub_left (hcard_le r) _
      · rw [hmax_eq r₀]
        exact Nat.sub_lt_sub_left
          (Nat.lt_of_lt_of_le hr₀ (hmax_eq r₀ ▸ rels_card_le_maxRelTuples hspec.1 r₀)) hr₀

/-- Guaranteed termination of naive RHL evaluation for every surjective RHL theory on any
finite well-formed initial structure (`main.tex:369`). -/
theorem naiveRHL_surjective_terminates {sig : RHLSignature.{0, 0}}
    (T : List (RHLSequent sig)) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    [Finite sig.Sorts] [Finite sig.Rels]
    (hsurj : ∀ seq ∈ T, seq.IsSurjective)
    (st₀ : FinRHLState sig) (hwf : st₀.WellFormed) :
    ∃ k : ℕ, (naiveRHLStep T (naiveRHLRun T st₀ k)).2 = false := by
  have : Fintype sig.Sorts := Fintype.ofFinite sig.Sorts
  have : Fintype sig.Rels := Fintype.ofFinite sig.Rels
  have hstep_lex : ∀ (st : FinRHLState sig), st.WellFormed →
      (naiveRHLStep T st).2 = true →
      Prod.Lex (· < ·) (· < ·)
        (totalNumClasses (naiveRHLStep T st).1, missingTuples (naiveRHLStep T st).1)
        (totalNumClasses st, missingTuples st) := by
    intro st hst_wf
    have hnorm_meas : ∀ (u : FinRHLState sig), u.WellFormed →
        totalNumClasses u.normalize = totalNumClasses u ∧
        missingTuples u.normalize = missingTuples u := by
      intro u hu
      refine ⟨rfl, ?_⟩
      simp only [missingTuples, maxRelTuples, FinRHLState.normalize_normalize_rels]
      rfl
    have hmatch_le : ∀ (u : FinRHLState sig) (hu : u.WellFormed) (seq : RHLSequent sig)
        (hseq : seq ∈ T) (ρ : Fin seq.nPrem → ℕ)
        (hρb : ∀ v, ρ v < (u.uf (seq.premSort v)).size),
        (applyConclusionMatch u seq ρ).1.WellFormed ∧
        (∀ s, ((applyConclusionMatch u seq ρ).1.uf s).size = (u.uf s).size) ∧
        ((applyConclusionMatch u seq ρ).2 = true → Prod.Lex (· < ·) (· < ·)
          (totalNumClasses (applyConclusionMatch u seq ρ).1,
            missingTuples (applyConclusionMatch u seq ρ).1)
          (totalNumClasses u, missingTuples u)) ∧
        ((applyConclusionMatch u seq ρ).2 = false → (applyConclusionMatch u seq ρ).1 = u) := by
      intro u hu seq hseq ρ hρb
      have hp := applyConclusionMatch_surj_progress u hu seq (hsurj seq hseq) ρ hρb
      have hwf' : (applyConclusionMatch u seq ρ).1.WellFormed := by
        by_cases hex : HasCanonExtension u seq ρ
        · rw [applyConclusionMatch_of_hasCanonExtension hex]; exact hu
        · rw [applyConclusionMatch_of_not_hasCanonExtension hex]
          have hzero : seq.nExt = 0 := (RHLSequent.isSurjective_iff seq).mp (hsurj seq hseq)
          have hp_eq := pushFreshVars_zero u.uf hzero seq.extSort
          have hst₁ : ({ u with uf := (pushFreshVars u.uf seq.nExt seq.extSort).1 } :
              FinRHLState sig) = u := by cases u; simp [hp_eq]
          rw [hst₁]
          exact (applyConclusionAtoms_spec u hu _ (fun x ↦ by
            cases x with
            | inl v => exact hρb v
            | inr w => exact Fin.elim0 (hzero ▸ w)) seq.conclusion).1
      refine ⟨hwf', hp.1, fun ht ↦ ?_, fun hf ↦ (applyConclusionMatch_eq_of_snd_false u hf).1⟩
      rcases hp.2.2 ht with hlt | ⟨heq, hmlt⟩
      · exact Prod.Lex.left _ _ hlt
      · rw [heq]; exact Prod.Lex.right _ hmlt
    have hlex_trans : ∀ {x y z : ℕ × ℕ},
        (Prod.Lex (· < ·) (· < ·) x y ∨ x = y) →
        (Prod.Lex (· < ·) (· < ·) y z ∨ y = z) →
        (Prod.Lex (· < ·) (· < ·) x z ∨ x = z) := by
      rintro x y z (h1 | rfl) (h2 | rfl)
      · exact .inl (Trans.trans h1 h2)
      · exact .inl h1
      · exact .inl h2
      · exact .inr rfl
    have hinner : ∀ (seq : RHLSequent sig) (hseq : seq ∈ T) (ms : List (Fin seq.nPrem → ℕ))
        (hms : ∀ ρ ∈ ms, ∀ v, ρ v < (st.uf (seq.premSort v)).size)
        (cur : FinRHLState sig) (b : Bool) (hcur_wf : cur.WellFormed)
        (hcur_sz : ∀ s, (cur.uf s).size = (st.uf s).size),
        (ms.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin seq.nPrem → ℕ) ↦
          let m := applyConclusionMatch acc'.1 seq ρ; (m.1, acc'.2 || m.2)) (cur, b)).1.WellFormed ∧
        (∀ s, ((ms.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin seq.nPrem → ℕ) ↦
          let m := applyConclusionMatch acc'.1 seq ρ; (m.1, acc'.2 || m.2)) (cur, b)).1.uf s).size =
          (st.uf s).size) ∧
        (Prod.Lex (· < ·) (· < ·)
          (totalNumClasses (ms.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin seq.nPrem → ℕ) ↦
            let m := applyConclusionMatch acc'.1 seq ρ; (m.1, acc'.2 || m.2)) (cur, b)).1,
           missingTuples (ms.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin seq.nPrem → ℕ) ↦
            let m := applyConclusionMatch acc'.1 seq ρ; (m.1, acc'.2 || m.2)) (cur, b)).1)
          (totalNumClasses cur, missingTuples cur) ∨
          (totalNumClasses (ms.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin seq.nPrem → ℕ) ↦
            let m := applyConclusionMatch acc'.1 seq ρ; (m.1, acc'.2 || m.2)) (cur, b)).1,
           missingTuples (ms.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin seq.nPrem → ℕ) ↦
            let m := applyConclusionMatch acc'.1 seq ρ; (m.1, acc'.2 || m.2)) (cur, b)).1) =
          (totalNumClasses cur, missingTuples cur)) ∧
        (b = false →
          (ms.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin seq.nPrem → ℕ) ↦
            let m := applyConclusionMatch acc'.1 seq ρ; (m.1, acc'.2 || m.2)) (cur, b)).2 = true →
          Prod.Lex (· < ·) (· < ·)
            (totalNumClasses (ms.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin seq.nPrem →
              ℕ) ↦
              let m := applyConclusionMatch acc'.1 seq ρ; (m.1, acc'.2 || m.2)) (cur, b)).1,
             missingTuples (ms.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin seq.nPrem → ℕ) ↦
              let m := applyConclusionMatch acc'.1 seq ρ; (m.1, acc'.2 || m.2)) (cur, b)).1)
            (totalNumClasses cur, missingTuples cur)) := by
      intro seq hseq ms
      induction ms with
      | nil =>
        intro _ cur b hcur_wf hcur_sz
        exact ⟨hcur_wf, hcur_sz, .inr rfl, fun hb ht ↦ by rw [hb] at ht; cases ht⟩
      | cons ρ rest ih =>
        intro hms cur b hcur_wf hcur_sz
        simp only [List.foldl_cons]
        have hρb : ∀ v, ρ v < (cur.uf (seq.premSort v)).size := fun v ↦ by
          rw [hcur_sz]; exact hms ρ List.mem_cons_self v
        obtain ⟨hm_wf, hm_sz, hm_lt, hm_eq⟩ := hmatch_le cur hcur_wf seq hseq ρ hρb
        set m := applyConclusionMatch cur seq ρ
        obtain ⟨hr_wf, hr_sz, hr_le, hr_lt⟩ := ih (fun ρ' hρ' ↦ hms ρ' (List.mem_cons_of_mem _ hρ'))
          m.1 (b || m.2) hm_wf (fun s ↦ (hm_sz s).trans (hcur_sz s))
        have hm_le : Prod.Lex (· < ·) (· < ·) (totalNumClasses m.1, missingTuples m.1)
            (totalNumClasses cur, missingTuples cur) ∨
            (totalNumClasses m.1, missingTuples m.1) =
              (totalNumClasses cur, missingTuples cur) := by
          cases hm2 : m.2
          · rw [hm_eq hm2]; exact .inr rfl
          · exact .inl (hm_lt hm2)
        refine ⟨hr_wf, hr_sz, hlex_trans hr_le hm_le, fun hb ht ↦ ?_⟩
        cases hm2 : m.2
        · have hb' : (b || m.2) = false := by simp [hb, hm2]
          have h1 := hr_lt hb' (by simpa [m, hm2] using ht)
          have hm1 : m.1 = cur := hm_eq hm2
          simpa [m, hm1, hm2] using h1
        · rcases hr_le with h1 | h1
          · exact Trans.trans (by simpa [m, hm2] using h1) (hm_lt hm2)
          · have h1' : (totalNumClasses (rest.foldl (fun (acc' : FinRHLState sig × Bool)
                (ρ : Fin seq.nPrem → ℕ) ↦
                ((applyConclusionMatch acc'.1 seq ρ).1,
                  acc'.2 || (applyConclusionMatch acc'.1 seq ρ).2)) (m.1, b || true)).1,
              missingTuples (rest.foldl (fun (acc' : FinRHLState sig × Bool)
                (ρ : Fin seq.nPrem → ℕ) ↦
                ((applyConclusionMatch acc'.1 seq ρ).1,
                  acc'.2 || (applyConclusionMatch acc'.1 seq ρ).2)) (m.1, b || true)).1) =
              (totalNumClasses m.1, missingTuples m.1) := by simpa [m, hm2] using h1
            rw [h1']; exact hm_lt hm2
    have houter : ∀ (items : List (Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)))
        (hitems : ∀ it ∈ items, it.1 ∈ T ∧ ∀ ρ ∈ it.2, ∀ v, ρ v < (st.uf (it.1.premSort v)).size)
        (cur : FinRHLState sig) (b : Bool) (hcur_wf : cur.WellFormed)
        (hcur_sz : ∀ s, (cur.uf s).size = (st.uf s).size),
        (items.foldl (fun (acc : FinRHLState sig × Bool)
            (item : Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)) ↦
          item.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
            let m := applyConclusionMatch acc'.1 item.1 ρ; (m.1, acc'.2 || m.2)) acc)
          (cur, b)).1.WellFormed ∧
        (∀ s, ((items.foldl (fun (acc : FinRHLState sig × Bool)
            (item : Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)) ↦
          item.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
            let m := applyConclusionMatch acc'.1 item.1 ρ; (m.1, acc'.2 || m.2)) acc)
          (cur, b)).1.uf s).size = (st.uf s).size) ∧
        (Prod.Lex (· < ·) (· < ·)
          (totalNumClasses (items.foldl (fun (acc : FinRHLState sig × Bool)
              (item : Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)) ↦
            item.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
              let m := applyConclusionMatch acc'.1 item.1 ρ; (m.1, acc'.2 || m.2)) acc)
            (cur, b)).1,
           missingTuples (items.foldl (fun (acc : FinRHLState sig × Bool)
              (item : Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)) ↦
            item.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
              let m := applyConclusionMatch acc'.1 item.1 ρ; (m.1, acc'.2 || m.2)) acc)
            (cur, b)).1)
          (totalNumClasses cur, missingTuples cur) ∨
          (totalNumClasses (items.foldl (fun (acc : FinRHLState sig × Bool)
              (item : Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)) ↦
            item.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
              let m := applyConclusionMatch acc'.1 item.1 ρ; (m.1, acc'.2 || m.2)) acc)
            (cur, b)).1,
           missingTuples (items.foldl (fun (acc : FinRHLState sig × Bool)
              (item : Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)) ↦
            item.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
              let m := applyConclusionMatch acc'.1 item.1 ρ; (m.1, acc'.2 || m.2)) acc)
            (cur, b)).1) =
          (totalNumClasses cur, missingTuples cur)) ∧
        (b = false →
          (items.foldl (fun (acc : FinRHLState sig × Bool)
              (item : Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)) ↦
            item.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
              let m := applyConclusionMatch acc'.1 item.1 ρ; (m.1, acc'.2 || m.2)) acc)
            (cur, b)).2 = true →
          Prod.Lex (· < ·) (· < ·)
            (totalNumClasses (items.foldl (fun (acc : FinRHLState sig × Bool)
                (item : Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)) ↦
              item.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
                let m := applyConclusionMatch acc'.1 item.1 ρ; (m.1, acc'.2 || m.2)) acc)
              (cur, b)).1,
             missingTuples (items.foldl (fun (acc : FinRHLState sig × Bool)
                (item : Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)) ↦
              item.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
                let m := applyConclusionMatch acc'.1 item.1 ρ; (m.1, acc'.2 || m.2)) acc)
              (cur, b)).1)
            (totalNumClasses cur, missingTuples cur)) := by
      intro items
      induction items with
      | nil =>
        intro _ cur b hcur_wf hcur_sz
        exact ⟨hcur_wf, hcur_sz, .inr rfl, fun hb ht ↦ by rw [hb] at ht; cases ht⟩
      | cons it rest ih =>
        intro hitems cur b hcur_wf hcur_sz
        simp only [List.foldl_cons]
        have hit := hitems it List.mem_cons_self
        obtain ⟨h1_wf, h1_sz, h1_le, h1_lt⟩ := hinner it.1 hit.1 it.2 hit.2 cur b hcur_wf hcur_sz
        set mid := it.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin it.1.nPrem → ℕ) ↦
          let m := applyConclusionMatch acc'.1 it.1 ρ; (m.1, acc'.2 || m.2)) (cur, b)
        obtain ⟨h2_wf, h2_sz, h2_le, h2_lt⟩ :=
          ih (fun it' hit' ↦ hitems it' (List.mem_cons_of_mem _ hit')) mid.1 mid.2 h1_wf h1_sz
        refine ⟨h2_wf, h2_sz, hlex_trans h2_le h1_le, fun hb ht ↦ ?_⟩
        cases hm2 : mid.2
        · rcases h1_le with h1 | h1
          · exact Trans.trans (h2_lt hm2 ht) h1
          · rw [← h1]; exact h2_lt hm2 ht
        · rcases h2_le with h2 | h2
          · exact Trans.trans h2 (h1_lt hb hm2)
          · rw [h2]; exact h1_lt hb hm2
    let items := T.map fun seq ↦ (⟨seq, (findMatches st seq).toList⟩ :
      Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ))
    have hitems : ∀ it ∈ items, it.1 ∈ T ∧
        ∀ ρ ∈ it.2, ∀ v, ρ v < (st.uf (it.1.premSort v)).size := by
      intro it hit
      rcases List.mem_map.mp hit with ⟨seq, hseq, rfl⟩
      refine ⟨hseq, fun ρ hρ v ↦ ?_⟩
      exact (mem_ufRoots.mp (((mem_findMatches_iff st seq ρ).mp (Finset.mem_toList.mp hρ)).1 v)).1
    obtain ⟨ha_wf, _, _, ha_lt⟩ := houter items hitems st false hst_wf (fun _ ↦ rfl)
    intro htrue
    rw [naiveRHLStep_snd] at htrue
    have hm := hnorm_meas _ ha_wf
    have hlt := ha_lt rfl htrue
    rw [naiveRHLStep_fst]
    simpa only [items, hm.1, hm.2] using hlt
  have hwf_run : ∀ n, (naiveRHLRun T st₀ n).WellFormed := by
    intro n; induction n with
    | zero => exact hwf
    | succ n ih => exact ((FinRHLState.isCanonical_iff _).mp (naiveRHLStep_spec T _ ih).1).1
  have hterm : ∀ (p : ℕ × ℕ) (n : ℕ),
      (totalNumClasses (naiveRHLRun T st₀ n), missingTuples (naiveRHLRun T st₀ n)) = p →
      ∃ k, (naiveRHLStep T (naiveRHLRun T st₀ k)).2 = false := by
    intro p
    refine WellFounded.induction
      (C := fun p ↦ ∀ n,
        (totalNumClasses (naiveRHLRun T st₀ n), missingTuples (naiveRHLRun T st₀ n)) = p →
        ∃ k, (naiveRHLStep T (naiveRHLRun T st₀ k)).2 = false)
      (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf p ?_
    intro p ih n hp
    cases h : (naiveRHLStep T (naiveRHLRun T st₀ n)).2
    · exact ⟨n, h⟩
    · have hlt := hstep_lex (naiveRHLRun T st₀ n) (hwf_run n) h
      rw [hp] at hlt
      exact ih _ hlt (n + 1) rfl
  exact hterm _ 0 rfl

/-! ### Specialization to equality-free naive Datalog (`main.tex:210-268`) -/

/-- For an equality-free theory, `applyConclusionAtom` never modifies `uf`, so every union-find
structure remains completely unchanged on surjective equality-free steps (`main.tex:210-268`). -/
theorem applyConclusionAtoms_equalityFree_uf {sig : RHLSignature.{0, 0}}
    {α : Type*} {varSort : α → sig.Sorts} (st : FinRHLState sig)
    [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    (assign : α → ℕ) (atoms : List (RHLAtom sig varSort))
    (heqfree : ∀ a ∈ atoms, a.isEq = false) :
    (applyConclusionAtoms st assign atoms).uf = st.uf := by
  induction atoms generalizing st with
  | nil => rfl
  | cons a rest ih =>
    rw [applyConclusionAtoms_cons]
    have hrest := ih (applyConclusionAtom st assign a)
      (fun b hb ↦ heqfree b (List.mem_cons_of_mem _ hb))
    rw [hrest]
    have ha := heqfree a List.mem_cons_self
    cases a with
    | rel _ _ _ => rfl
    | sort _ => rfl
    | eq _ _ _ => simp at ha

/-- Surjective equality-free theories never modify `uf` during `naiveRHLStep`, recovering naive
Datalog evaluation (`main.tex:210-268`). -/
theorem naiveRHLStep_surjective_equalityFree_uf {sig : RHLSignature.{0, 0}}
    (T : List (RHLSequent sig)) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    (hsurj : ∀ seq ∈ T, seq.IsSurjective) (heqfree : ∀ seq ∈ T, seq.IsEqualityFree)
    (st : FinRHLState sig) :
    (naiveRHLStep T st).1.uf = st.uf := by
  have hmatch : ∀ (seq : RHLSequent sig), seq ∈ T → ∀ (u : FinRHLState sig) (ρ : Fin seq.nPrem → ℕ),
      (applyConclusionMatch u seq ρ).1.uf = u.uf := by
    intro seq hseq u ρ
    by_cases hex : HasCanonExtension u seq ρ
    · rw [applyConclusionMatch_of_hasCanonExtension hex]
    · rw [applyConclusionMatch_of_not_hasCanonExtension hex]
      have hzero : seq.nExt = 0 := (RHLSequent.isSurjective_iff seq).mp (hsurj seq hseq)
      have hp_eq := pushFreshVars_zero u.uf hzero seq.extSort
      have hst₁ : ({ u with uf := (pushFreshVars u.uf seq.nExt seq.extSort).1 } :
          FinRHLState sig) = u := by cases u; simp [hp_eq]
      rw [hst₁]
      exact applyConclusionAtoms_equalityFree_uf u _ seq.conclusion
        ((RHLSequent.isEqualityFree_iff seq).mp (heqfree seq hseq)).2
  have hfold_inner : ∀ (seq : RHLSequent sig), seq ∈ T → ∀ (ms : List (Fin seq.nPrem → ℕ))
      (acc : FinRHLState sig × Bool),
      (ms.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin seq.nPrem → ℕ) ↦
        let m := applyConclusionMatch acc'.1 seq ρ; (m.1, acc'.2 || m.2)) acc).1.uf = acc.1.uf := by
    intro seq hseq ms
    induction ms with
    | nil => intro _; rfl
    | cons ρ rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih, hmatch seq hseq]
  have hfold_outer : ∀ (items : List (Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ))),
      (∀ it ∈ items, it.1 ∈ T) → ∀ (acc : FinRHLState sig × Bool),
      (items.foldl (fun (acc : FinRHLState sig × Bool)
          (item : Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)) ↦
        item.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
          let m := applyConclusionMatch acc'.1 item.1 ρ; (m.1, acc'.2 || m.2)) acc) acc).1.uf =
        acc.1.uf := by
    intro items
    induction items with
    | nil => intro _ _; rfl
    | cons it rest ih =>
      intro hit acc
      simp only [List.foldl_cons]
      rw [ih (fun it' h ↦ hit it' (List.mem_cons_of_mem _ h)),
        hfold_inner it.1 (hit it List.mem_cons_self)]
  exact hfold_outer _ (fun it hit ↦ by
    rcases List.mem_map.mp hit with ⟨seq, hseq, rfl⟩; exact hseq) (st, false)

end Papers.arxiv_2302_05792
