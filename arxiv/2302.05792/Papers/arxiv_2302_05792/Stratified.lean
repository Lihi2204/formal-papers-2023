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


public import Papers.arxiv_2302_05792.EvalSurjective
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card

/-!
# Stratified RHL Evaluation and the Retraction Theory

Formalizes the non-surjective infinite-free-model counterexample (`main.tex:370`), the stratified
RHL evaluation algorithm (`main.tex:421-425`), and the retraction theory `f : A ⇄ B : g` with
`g(f(x)) = x` (`main.tex:375-389`) from Martin E. Bidlingmaier, *An Evaluation Algorithm for
Datalog with Equality* (`arXiv:2302.05792`).

## Main definitions

* `Papers.arxiv_2302_05792.surjPart`, `nonSurjPart`, `surjClosure`, `stratifiedRHLStep`,
  `stratifiedRHLRun`: stratified inner-surjective / outer-non-surjective evaluation.
* `Papers.arxiv_2302_05792.RetractSort`, `RetractRel`, `retractSig`, `retractTheory`,
  `retractInit`: the retraction RHL theory and initial structure `A = {a₀}, B = ∅`.

## Main results

* `nonSurjective_no_finite_weaklyFree_model`: a non-surjective RHL theory whose weakly free
  models over a 1-element finite structure are necessarily infinite (`main.tex:370`).
* `stratifiedRHL_terminating_weaklyFree`, `stratifiedRHL_terminating_stronglyFree`:
  termination of stratified evaluation yields weakly/strongly free models (`main.tex:421-425`).
* `retractTheory_isStrong`: the retraction theory is strong.
-/

public section

namespace Papers.arxiv_2302_05792

/-! ### Non-surjective theory with no finite weakly free model (`main.tex:370`) -/

/-- Single-sort signature with one binary relation representing a successor graph. -/
abbrev succSig : RHLSignature.{0, 0} where
  Sorts := Unit
  Rels := Unit
  arity _ := [(), ()]

/-- The single non-surjective totality sequent `x : () ⟹ ∃ y : (), succ(x, y)`. -/
abbrev succTotalSequent : RHLSequent succSig where
  nPrem := 1
  premSort _ := ()
  premise := [.sort 0]
  nExt := 1
  extSort _ := ()
  conclusion := [.rel () (fun i ↦ if i.1 = 0 then .inl 0 else .inr 0) (fun _ ↦ rfl)]

/-- A 1-element finite structure over `succSig` with empty successor relation. -/
abbrev succInitStruct : RHLStructure.{0, 0, 0} succSig where
  carrier _ := Unit
  interp _ := ∅

/-- Every weakly free model of the non-surjective successor-totality theory over the 1-element
structure `succInitStruct` has an infinite carrier (`main.tex:370`). -/
theorem nonSurjective_no_finite_weaklyFree_model (F : RHLStructure.{0, 0, 0} succSig)
    (η : RHLHom succInitStruct F)
    (hF : IsWeaklyFree.{0, 0, 0, 0, 0} [succTotalSequent] succInitStruct F η) :
    ¬ Finite (F.carrier ()) := by
  have hF_sat : SatisfiesTheory F [succTotalSequent] := ((isWeaklyFree_iff _ _ _ _).mp hF).1
  have hF_ext := ((isWeaklyFree_iff _ _ _ _).mp hF).2
  let N : RHLStructure.{0, 0, 0} succSig :=
    { carrier := fun _ ↦ ℕ
      interp := fun () ↦ { t | t ⟨1, by decide⟩ = t ⟨0, by decide⟩ + 1 } }
  have hN_sat : SatisfiesTheory N [succTotalSequent] := by
    rw [satisfiesTheory_iff]
    intro seq hseq
    rcases List.mem_singleton.mp hseq with rfl
    rw [satisfiesSequent_iff]
    intro ρ _
    refine ⟨fun _ ↦ ρ 0 + 1, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl
    rw [satisfiesAtom_rel]
    rfl
  let f : RHLHom succInitStruct N :=
    { toFun := fun _ _ ↦ 0
      map_rel := fun _ _ h ↦ False.elim h }
  obtain ⟨h, hh⟩ := hF_ext N hN_sat f
  have hstep : ∀ x : F.carrier (), ∃ y : F.carrier (),
      ((fun i : Fin 2 ↦ if i.1 = 0 then x else y) : Tuple succSig F.carrier ()) ∈ F.interp () := by
    intro x
    have hseq := (satisfiesTheory_iff _ _).mp hF_sat succTotalSequent List.mem_cons_self
    have hprem : SatisfiesFormula F (fun _ : Fin 1 ↦ x) succTotalSequent.premise := by
      rw [satisfiesFormula_iff]
      intro a ha
      rcases List.mem_singleton.mp ha with rfl
      rw [satisfiesAtom_sort]
      trivial
    obtain ⟨τ, hτ⟩ := (satisfiesSequent_iff _ _).mp hseq (fun _ ↦ x) hprem
    have hconc := (satisfiesFormula_iff _ _ _).mp hτ _ List.mem_cons_self
    rw [satisfiesAtom_rel] at hconc
    refine ⟨τ 0, ?_⟩
    convert hconc using 1
    funext i
    rcases i with ⟨k, hk⟩
    match k with
    | 0 => rfl
    | 1 => rfl
  let chain : ℕ → F.carrier () := Nat.rec (η.toFun () ()) (fun _ x ↦ (hstep x).choose)
  have hchain_val : ∀ n, h.toFun () (chain n) = n := by
    intro n
    induction n with
    | zero => exact congrFun (congrFun (congrArg RHLHom.toFun hh) ()) ()
    | succ n ih =>
      have hrel :
          ((fun i : Fin 2 ↦ if i.1 = 0 then chain n else chain (n + 1)) :
            Tuple succSig F.carrier ()) ∈ F.interp () :=
        (hstep (chain n)).choose_spec
      have hmap := h.map_rel () _ hrel
      change h.toFun () (chain (n + 1)) = h.toFun () (chain n) + 1 at hmap
      simpa [ih] using hmap
  have hinj : Function.Injective chain := by
    intro m n hmn
    have := congrArg (h.toFun ()) hmn
    rwa [hchain_val m, hchain_val n] at this
  intro hfin
  exact @not_finite (F.carrier ()) (Infinite.of_injective chain hinj) hfin

/-! ### Stratified RHL evaluation (`main.tex:421-425`) -/

/-- Surjective sequents in a theory `T`. -/
@[expose]
def surjPart {sig : RHLSignature.{0, 0}} (T : List (RHLSequent sig)) : List (RHLSequent sig) :=
  T.filter (fun seq ↦ seq.nExt == 0)

/-- Non-surjective sequents in a theory `T`. -/
@[expose]
def nonSurjPart {sig : RHLSignature.{0, 0}} (T : List (RHLSequent sig)) : List (RHLSequent sig) :=
  T.filter (fun seq ↦ seq.nExt != 0)

/-- Membership in `surjPart T`. -/
theorem mem_surjPart_iff {sig : RHLSignature.{0, 0}} {T : List (RHLSequent sig)}
    {seq : RHLSequent sig} :
    seq ∈ surjPart T ↔ seq ∈ T ∧ seq.IsSurjective := by
  simp [surjPart, RHLSequent.isSurjective_iff]

/-- Membership in `nonSurjPart T`. -/
theorem mem_nonSurjPart_iff {sig : RHLSignature.{0, 0}} {T : List (RHLSequent sig)}
    {seq : RHLSequent sig} :
    seq ∈ nonSurjPart T ↔ seq ∈ T ∧ ¬ seq.IsSurjective := by
  simp [nonSurjPart, RHLSequent.isSurjective_iff]

/-- Inner loop of stratified evaluation: close a well-formed state `st` under all surjective
sequents of `T` (guaranteed to terminate by `naiveRHL_surjective_terminates`, `main.tex:423`). -/
noncomputable def surjClosure {sig : RHLSignature.{0, 0}}
    (T : List (RHLSequent sig)) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    [Finite sig.Sorts] [Finite sig.Rels] (st : FinRHLState sig) : FinRHLState sig := by
  classical
  exact if hwf : st.WellFormed then
    let k := Nat.find (naiveRHL_surjective_terminates (surjPart T)
      (fun seq hseq ↦ (mem_surjPart_iff.mp hseq).2) st hwf)
    (naiveRHLStep (surjPart T) (naiveRHLRun (surjPart T) st k)).1
  else
    st

/-- One outer iteration of stratified RHL evaluation (`main.tex:421-424`):
first close `st` under all surjective sequents of `T`, then perform one step of matching and
adjoining conclusions of non-surjective sequents. -/
@[expose]
noncomputable def stratifiedRHLStep {sig : RHLSignature.{0, 0}}
    (T : List (RHLSequent sig)) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    [Finite sig.Sorts] [Finite sig.Rels] (st : FinRHLState sig) : FinRHLState sig × Bool :=
  naiveRHLStep (nonSurjPart T) (surjClosure T st)

/-- Resulting state after one outer iteration of `stratifiedRHLStep`. -/
theorem stratifiedRHLStep_fst {sig : RHLSignature.{0, 0}}
    (T : List (RHLSequent sig)) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    [Finite sig.Sorts] [Finite sig.Rels] (st : FinRHLState sig) :
    (stratifiedRHLStep T st).1 = (naiveRHLStep (nonSurjPart T) (surjClosure T st)).1 := rfl

/-- Change flag returned by one outer iteration of `stratifiedRHLStep`. -/
theorem stratifiedRHLStep_snd {sig : RHLSignature.{0, 0}}
    (T : List (RHLSequent sig)) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    [Finite sig.Sorts] [Finite sig.Rels] (st : FinRHLState sig) :
    (stratifiedRHLStep T st).2 = (naiveRHLStep (nonSurjPart T) (surjClosure T st)).2 := rfl

/-- Iterate `stratifiedRHLStep` `n` times starting from `st₀`. -/
@[expose]
noncomputable def stratifiedRHLRun {sig : RHLSignature.{0, 0}}
    (T : List (RHLSequent sig)) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    [Finite sig.Sorts] [Finite sig.Rels] (st₀ : FinRHLState sig) : ℕ → FinRHLState sig
  | 0 => st₀
  | n + 1 => (stratifiedRHLStep T (stratifiedRHLRun T st₀ n)).1

private theorem naiveRHLStep_surjective_size_eq {sig : RHLSignature.{0, 0}}
    [DecidableEq sig.Sorts] [DecidableEq sig.Rels] (T : List (RHLSequent sig))
    (hsurj : ∀ seq ∈ T, seq.IsSurjective) (st : FinRHLState sig) (hwf : st.WellFormed) :
    ∀ s, ((naiveRHLStep T st).1.uf s).size = (st.uf s).size := by
  have hpush0 : ∀ (uf : sig.Sorts → Batteries.UnionFind) {n : ℕ} (hn : n = 0)
      (es : Fin n → sig.Sorts), (pushFreshVars uf n es).1 = uf := by
    intro uf n hn es; subst hn; rfl
  have hmatch : ∀ (seq : RHLSequent sig), seq ∈ T → ∀ (u : FinRHLState sig), u.WellFormed →
      ∀ (ρ : Fin seq.nPrem → ℕ), (∀ v, ρ v < (u.uf (seq.premSort v)).size) →
        (applyConclusionMatch u seq ρ).1.WellFormed ∧
        ∀ s, ((applyConclusionMatch u seq ρ).1.uf s).size = (u.uf s).size := by
    intro seq hseq u hu ρ hρb
    by_cases hex : HasCanonExtension u seq ρ
    · rw [applyConclusionMatch_of_hasCanonExtension hex]
      exact ⟨hu, fun _ ↦ rfl⟩
    · rw [applyConclusionMatch_of_not_hasCanonExtension hex]
      have hzero : seq.nExt = 0 := (RHLSequent.isSurjective_iff seq).mp (hsurj seq hseq)
      have hp_eq := hpush0 u.uf hzero seq.extSort
      have hst₁ : ({ u with uf := (pushFreshVars u.uf seq.nExt seq.extSort).1 } :
          FinRHLState sig) = u := by cases u; simp [hp_eq]
      rw [hst₁]
      have hsp := applyConclusionAtoms_spec u hu
        (Sum.elim ρ (pushFreshVars u.uf seq.nExt seq.extSort).2) (fun x ↦ by
        cases x with
        | inl v => exact hρb v
        | inr w => exact Fin.elim0 (hzero ▸ w)) seq.conclusion
      exact ⟨hsp.1, hsp.2.2.1⟩
  have hinner : ∀ (seq : RHLSequent sig), seq ∈ T → ∀ (ms : List (Fin seq.nPrem → ℕ)),
      (∀ ρ ∈ ms, ∀ v, ρ v < (st.uf (seq.premSort v)).size) →
      ∀ (cur : FinRHLState sig) (b : Bool), cur.WellFormed →
      (∀ s, (cur.uf s).size = (st.uf s).size) →
      (ms.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin seq.nPrem → ℕ) ↦
        let m := applyConclusionMatch acc'.1 seq ρ; (m.1, acc'.2 || m.2)) (cur, b)).1.WellFormed ∧
      ∀ s, ((ms.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin seq.nPrem → ℕ) ↦
        let m := applyConclusionMatch acc'.1 seq ρ; (m.1, acc'.2 || m.2)) (cur, b)).1.uf s).size =
        (st.uf s).size := by
    intro seq hseq ms
    induction ms with
    | nil => intro _ cur b hwf' hsz'; exact ⟨hwf', hsz'⟩
    | cons ρ rest ih =>
      intro hms cur b hwf' hsz'
      simp only [List.foldl_cons]
      have hm := hmatch seq hseq cur hwf' ρ (fun v ↦ by
        rw [hsz']; exact hms ρ List.mem_cons_self v)
      exact ih (fun ρ' hρ' ↦ hms ρ' (List.mem_cons_of_mem _ hρ')) _ _ hm.1
        (fun s ↦ (hm.2 s).trans (hsz' s))
  have houter : ∀ (items : List (Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ))),
      (∀ it ∈ items, it.1 ∈ T ∧ ∀ ρ ∈ it.2, ∀ v, ρ v < (st.uf (it.1.premSort v)).size) →
      ∀ (cur : FinRHLState sig) (b : Bool), cur.WellFormed →
      (∀ s, (cur.uf s).size = (st.uf s).size) →
      (items.foldl (fun (acc : FinRHLState sig × Bool)
          (item : Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)) ↦
        item.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
          let m := applyConclusionMatch acc'.1 item.1 ρ; (m.1, acc'.2 || m.2)) acc)
        (cur, b)).1.WellFormed ∧
      ∀ s, ((items.foldl (fun (acc : FinRHLState sig × Bool)
          (item : Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)) ↦
        item.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
          let m := applyConclusionMatch acc'.1 item.1 ρ; (m.1, acc'.2 || m.2)) acc)
        (cur, b)).1.uf s).size = (st.uf s).size := by
    intro items
    induction items with
    | nil => intro _ cur b hwf' hsz'; exact ⟨hwf', hsz'⟩
    | cons it rest ih =>
      intro hitems cur b hwf' hsz'
      simp only [List.foldl_cons]
      have hit := hitems it List.mem_cons_self
      have h1 := hinner it.1 hit.1 it.2 hit.2 cur b hwf' hsz'
      exact ih (fun it' hit' ↦ hitems it' (List.mem_cons_of_mem _ hit')) _ _ h1.1 h1.2
  have hitems : ∀ it ∈ T.map (fun seq ↦ (⟨seq, (findMatches st seq).toList⟩ :
      Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ))),
      it.1 ∈ T ∧ ∀ ρ ∈ it.2, ∀ v, ρ v < (st.uf (it.1.premSort v)).size := by
    intro it hit
    rcases List.mem_map.mp hit with ⟨seq, hseq, rfl⟩
    refine ⟨hseq, fun ρ hρ v ↦ ?_⟩
    exact (mem_ufRoots.mp (((mem_findMatches_iff st seq ρ).mp (Finset.mem_toList.mp hρ)).1 v)).1
  exact (houter _ hitems st false hwf (fun _ ↦ rfl)).2

/-- Monotonicity of `MatchesAtomNat` under `Evolves`. -/
theorem matchesAtomNat_mono_pub {sig : RHLSignature.{0, 0}} {α : Type*}
    {varSort : α → sig.Sorts} {st₁ st₂ : FinRHLState sig} (h : Evolves st₁ st₂)
    {ρ : α → ℕ} {a : RHLAtom sig varSort} (ha : MatchesAtomNat st₁ ρ a) :
    MatchesAtomNat st₂ ρ a := by
  cases a with
  | rel r args hargs =>
    rw [matchesAtomNat_rel_iff] at ha ⊢
    rcases Finset.mem_image.mp ha with ⟨t₀, ht₀, heq⟩
    have hmem := h.rels_mono r t₀ ht₀
    have hfun : FinRHLState.normTuple st₂.uf r t₀ =
        FinRHLState.normTuple st₂.uf r (fun i ↦ ρ (args i)) := by
      funext i
      exact h.equiv_mono _ _ _ (congrFun heq i)
    rwa [← hfun]
  | eq u v heq =>
    rw [matchesAtomNat_eq_iff] at ha ⊢
    exact h.equiv_mono _ _ _ ha
  | sort v =>
    rw [matchesAtomNat_sort_iff] at ha ⊢
    exact Nat.lt_of_lt_of_le ha (h.size_le _)

private theorem naiveRHLStep_sub_hom_ext {sig : RHLSignature.{0, 0}} [DecidableEq sig.Sorts]
    [DecidableEq sig.Rels] (T T_sub : List (RHLSequent sig))
    (hsub : ∀ seq ∈ T_sub, seq ∈ T) (st : FinRHLState sig) (hwf : st.WellFormed)
    (hev : Evolves st (naiveRHLStep T_sub st).1) (N : RHLStructure.{0, 0, 0} sig)
    (hN : SatisfiesTheory N T) (h : RHLHom st.toRHLStructure N) :
    (∃ h' : RHLHom (naiveRHLStep T_sub st).1.toRHLStructure N, h'.comp hev.toHom = h) ∧
    (IsStrongTheory.{0, 0, 0} T →
      ∀ h₁ h₂ : RHLHom (naiveRHLStep T_sub st).1.toRHLStructure N,
        h₁.comp hev.toHom = h → h₂.comp hev.toHom = h → h₁ = h₂) := by
  have hinner : ∀ (seq : RHLSequent sig) (hseq : seq ∈ T) (ms : List (Fin seq.nPrem → ℕ))
      (hms : ∀ ρ ∈ ms, (∀ v, ρ v < (st.uf (seq.premSort v)).size) ∧
        ∀ a ∈ seq.premise, MatchesAtomNat st ρ a)
      (cur : FinRHLState sig) (b : Bool) (hcur_wf : cur.WellFormed) (hcur_ev : Evolves st cur),
      (ms.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin seq.nPrem → ℕ) ↦
        let m := applyConclusionMatch acc'.1 seq ρ; (m.1, acc'.2 || m.2)) (cur, b)).1.WellFormed ∧
      Evolves cur (ms.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin seq.nPrem → ℕ) ↦
        let m := applyConclusionMatch acc'.1 seq ρ; (m.1, acc'.2 || m.2)) (cur, b)).1 ∧
      ∀ (hev' : Evolves cur (ms.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin seq.nPrem → ℕ) ↦
          let m := applyConclusionMatch acc'.1 seq ρ; (m.1, acc'.2 || m.2)) (cur, b)).1)
        (g : RHLHom cur.toRHLStructure N),
        (∃ g' : RHLHom (ms.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin seq.nPrem → ℕ) ↦
          let m := applyConclusionMatch acc'.1 seq ρ; (m.1, acc'.2 || m.2)) (cur,
            b)).1.toRHLStructure N,
          g'.comp hev'.toHom = g) ∧
        (IsStrongTheory T →
          ∀ g₁ g₂ : RHLHom (ms.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin seq.nPrem → ℕ) ↦
            let m := applyConclusionMatch acc'.1 seq ρ; (m.1, acc'.2 || m.2)) (cur,
              b)).1.toRHLStructure N,
            g₁.comp hev'.toHom = g → g₂.comp hev'.toHom = g → g₁ = g₂) := by
    intro seq hseq ms
    induction ms with
    | nil =>
      intro _ cur b hcur_wf _
      simp only [List.foldl_nil]
      refine ⟨hcur_wf, Evolves.refl cur, fun hev' g ↦ ⟨⟨g, ?_⟩, fun _ g₁ g₂ e₁ e₂ ↦ ?_⟩⟩
      · rw [Subsingleton.elim hev' (Evolves.refl cur), Evolves.toHom_refl, RHLHom.comp_id]
      · rw [Subsingleton.elim hev' (Evolves.refl cur), Evolves.toHom_refl, RHLHom.comp_id] at e₁ e₂
        exact e₁.trans e₂.symm
    | cons ρ rest ih =>
      intro hms cur b hcur_wf hcur_ev
      simp only [List.foldl_cons]
      have hρ0 := hms ρ List.mem_cons_self
      have hρb : ∀ v, ρ v < (cur.uf (seq.premSort v)).size := fun v ↦
        Nat.lt_of_lt_of_le (hρ0.1 v) (hcur_ev.size_le _)
      have hρm : ∀ a ∈ seq.premise, MatchesAtomNat cur ρ a := fun a ha ↦
        matchesAtomNat_mono_pub hcur_ev (hρ0.2 a ha)
      have h1 := applyConclusionMatch_spec T cur hcur_wf seq hseq ρ hρb hρm
      set m := applyConclusionMatch cur seq ρ
      have h2 := ih (fun ρ' hρ' ↦ hms ρ' (List.mem_cons_of_mem _ hρ')) m.1 (b || m.2)
        h1.1 (hcur_ev.trans h1.2.1)
      refine ⟨h2.1, h1.2.1.trans h2.2.1, fun hev' g ↦ ?_⟩
      have hev_eq : hev' = h1.2.1.trans h2.2.1 := Subsingleton.elim _ _
      obtain ⟨⟨g₁, hg₁⟩, huniq₁⟩ := h1.2.2 h1.2.1 N hN g
      obtain ⟨⟨g₂, hg₂⟩, huniq₂⟩ := h2.2.2 h2.2.1 g₁
      refine ⟨⟨g₂, by rw [hev_eq, Evolves.toHom_trans h1.2.1 h2.2.1, ← RHLHom.comp_assoc,
        hg₂, hg₁]⟩, fun hstr gA gB eA eB ↦ ?_⟩
      rw [hev_eq, Evolves.toHom_trans h1.2.1 h2.2.1, ← RHLHom.comp_assoc] at eA eB
      have hA := huniq₁ hstr (gA.comp h2.2.1.toHom) g₁ eA hg₁
      have hB := huniq₁ hstr (gB.comp h2.2.1.toHom) g₁ eB hg₁
      exact huniq₂ hstr gA gB hA hB
  have houter : ∀ (items : List (Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)))
      (hitems : ∀ it ∈ items, it.1 ∈ T ∧
        ∀ ρ ∈ it.2, (∀ v, ρ v < (st.uf (it.1.premSort v)).size) ∧
          ∀ a ∈ it.1.premise, MatchesAtomNat st ρ a)
      (cur : FinRHLState sig) (b : Bool) (hcur_wf : cur.WellFormed) (hcur_ev : Evolves st cur),
      (items.foldl (fun (acc : FinRHLState sig × Bool)
          (item : Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)) ↦
        item.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
          let m := applyConclusionMatch acc'.1 item.1 ρ; (m.1, acc'.2 || m.2)) acc)
        (cur, b)).1.WellFormed ∧
      Evolves cur (items.foldl (fun (acc : FinRHLState sig × Bool)
          (item : Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)) ↦
        item.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
          let m := applyConclusionMatch acc'.1 item.1 ρ; (m.1, acc'.2 || m.2)) acc)
        (cur, b)).1 ∧
      ∀ (hev' : Evolves cur (items.foldl (fun (acc : FinRHLState sig × Bool)
            (item : Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)) ↦
          item.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
            let m := applyConclusionMatch acc'.1 item.1 ρ; (m.1, acc'.2 || m.2)) acc)
          (cur, b)).1)
        (g : RHLHom cur.toRHLStructure N),
        (∃ g' : RHLHom (items.foldl (fun (acc : FinRHLState sig × Bool)
            (item : Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)) ↦
          item.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
            let m := applyConclusionMatch acc'.1 item.1 ρ; (m.1, acc'.2 || m.2)) acc)
          (cur, b)).1.toRHLStructure N, g'.comp hev'.toHom = g) ∧
        (IsStrongTheory T →
          ∀ g₁ g₂ : RHLHom (items.foldl (fun (acc : FinRHLState sig × Bool)
              (item : Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)) ↦
            item.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
              let m := applyConclusionMatch acc'.1 item.1 ρ; (m.1, acc'.2 || m.2)) acc)
            (cur, b)).1.toRHLStructure N,
            g₁.comp hev'.toHom = g → g₂.comp hev'.toHom = g → g₁ = g₂) := by
    intro items
    induction items with
    | nil =>
      intro _ cur b hcur_wf _
      simp only [List.foldl_nil]
      refine ⟨hcur_wf, Evolves.refl cur, fun hev' g ↦ ⟨⟨g, ?_⟩, fun _ g₁ g₂ e₁ e₂ ↦ ?_⟩⟩
      · rw [Subsingleton.elim hev' (Evolves.refl cur), Evolves.toHom_refl, RHLHom.comp_id]
      · rw [Subsingleton.elim hev' (Evolves.refl cur), Evolves.toHom_refl, RHLHom.comp_id] at e₁ e₂
        exact e₁.trans e₂.symm
    | cons it rest ih =>
      intro hitems cur b hcur_wf hcur_ev
      simp only [List.foldl_cons]
      have hit := hitems it List.mem_cons_self
      have h1 := hinner it.1 hit.1 it.2 hit.2 cur b hcur_wf hcur_ev
      set mid := it.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin it.1.nPrem → ℕ) ↦
        let m := applyConclusionMatch acc'.1 it.1 ρ; (m.1, acc'.2 || m.2)) (cur, b)
      have h2 := ih (fun it' hit' ↦ hitems it' (List.mem_cons_of_mem _ hit')) mid.1 mid.2
        h1.1 (hcur_ev.trans h1.2.1)
      refine ⟨h2.1, h1.2.1.trans h2.2.1, fun hev' g ↦ ?_⟩
      have hev_eq : hev' = h1.2.1.trans h2.2.1 := Subsingleton.elim _ _
      obtain ⟨⟨g₁, hg₁⟩, huniq₁⟩ := h1.2.2 h1.2.1 g
      obtain ⟨⟨g₂, hg₂⟩, huniq₂⟩ := h2.2.2 h2.2.1 g₁
      refine ⟨⟨g₂, by rw [hev_eq, Evolves.toHom_trans h1.2.1 h2.2.1, ← RHLHom.comp_assoc,
        hg₂, hg₁]⟩, fun hstr gA gB eA eB ↦ ?_⟩
      rw [hev_eq, Evolves.toHom_trans h1.2.1 h2.2.1, ← RHLHom.comp_assoc] at eA eB
      have hA := huniq₁ hstr (gA.comp h2.2.1.toHom) g₁ eA hg₁
      have hB := huniq₁ hstr (gB.comp h2.2.1.toHom) g₁ eB hg₁
      exact huniq₂ hstr gA gB hA hB
  let items := T_sub.map fun seq ↦ (⟨seq, (findMatches st seq).toList⟩ :
    Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ))
  have hitems : ∀ it ∈ items, it.1 ∈ T ∧
      ∀ ρ ∈ it.2, (∀ v, ρ v < (st.uf (it.1.premSort v)).size) ∧
        ∀ a ∈ it.1.premise, MatchesAtomNat st ρ a := by
    intro it hit
    rcases List.mem_map.mp hit with ⟨seq, hseq, rfl⟩
    refine ⟨hsub seq hseq, fun ρ hρ ↦ ?_⟩
    have hm := (mem_findMatches_iff st seq ρ).mp (Finset.mem_toList.mp hρ)
    exact ⟨fun v ↦ (mem_ufRoots.mp (hm.1 v)).1, hm.2⟩
  have ha := houter items hitems st false hwf (Evolves.refl st)
  set applied := items.foldl (fun (acc : FinRHLState sig × Bool)
      (item : Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)) ↦
    item.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
      let m := applyConclusionMatch acc'.1 item.1 ρ; (m.1, acc'.2 || m.2)) acc) (st, false)
  have hev_norm : Evolves applied.1 applied.1.normalize := Evolves.toNormalize applied.1
  have hev_back : Evolves applied.1.normalize applied.1 := Evolves.fromNormalize applied.1
  revert hev
  rw [naiveRHLStep_fst]
  intro hev
  have hev_eq : hev = ha.2.1.trans hev_norm := Subsingleton.elim _ _
  obtain ⟨⟨h₁, hh₁⟩, huniq₁⟩ := ha.2.2 ha.2.1 h
  refine ⟨⟨h₁.comp hev_back.toHom, ?_⟩, fun hstr g₁ g₂ eg₁ eg₂ ↦ ?_⟩
  · rw [hev_eq, Evolves.toHom_trans ha.2.1 hev_norm, ← RHLHom.comp_assoc,
      RHLHom.comp_assoc h₁ hev_back.toHom hev_norm.toHom,
      Evolves.toHom_fromNormalize_comp_toNormalize, RHLHom.comp_id, hh₁]
  · change RHLHom applied.1.normalize.toRHLStructure N at g₁ g₂
    change g₁.comp hev.toHom = h at eg₁
    change g₂.comp hev.toHom = h at eg₂
    rw [hev_eq, Evolves.toHom_trans ha.2.1 hev_norm, ← RHLHom.comp_assoc] at eg₁ eg₂
    have hmid := huniq₁ hstr (g₁.comp hev_norm.toHom) (g₂.comp hev_norm.toHom) eg₁ eg₂
    calc g₁ = g₁.comp (RHLHom.id _) := (RHLHom.comp_id g₁).symm
      _ = g₁.comp (hev_norm.toHom.comp hev_back.toHom) := by
          rw [Evolves.toHom_toNormalize_comp_fromNormalize]
      _ = (g₁.comp hev_norm.toHom).comp hev_back.toHom := (RHLHom.comp_assoc _ _ _).symm
      _ = (g₂.comp hev_norm.toHom).comp hev_back.toHom := by rw [hmid]
      _ = g₂.comp (hev_norm.toHom.comp hev_back.toHom) := RHLHom.comp_assoc _ _ _
      _ = g₂.comp (RHLHom.id _) := by rw [Evolves.toHom_toNormalize_comp_fromNormalize]
      _ = g₂ := RHLHom.comp_id g₂

/-- Specification of `surjClosure`: preserves canonicality and sort sizes, evolves monotonically,
satisfies all surjective sequents of `T`, and extends homomorphisms into any `N ⊨ T` uniquely. -/
theorem surjClosure_spec {sig : RHLSignature.{0, 0}}
    (T : List (RHLSequent sig)) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    [Finite sig.Sorts] [Finite sig.Rels] (st : FinRHLState sig) (hwf : st.WellFormed) :
    (surjClosure T st).IsCanonical ∧ Evolves st (surjClosure T st) ∧
    (∀ s, ((surjClosure T st).uf s).size = (st.uf s).size) ∧
    SatisfiesTheory (surjClosure T st).toRHLStructure (surjPart T) ∧
    ∀ (hev : Evolves st (surjClosure T st)) (N : RHLStructure.{0, 0, 0} sig),
      SatisfiesTheory N T →
      ∀ (h : RHLHom st.toRHLStructure N),
        ∃! (h' : RHLHom (surjClosure T st).toRHLStructure N), h'.comp hev.toHom = h := by
  classical
  have hsurj : ∀ seq ∈ surjPart T, seq.IsSurjective := fun seq hseq ↦ (mem_surjPart_iff.mp hseq).2
  set ex := naiveRHL_surjective_terminates (surjPart T) hsurj st hwf
  set k := Nat.find ex
  have hstop : (naiveRHLStep (surjPart T) (naiveRHLRun (surjPart T) st k)).2 = false :=
    Nat.find_spec ex
  have hdef : surjClosure T st =
      (naiveRHLStep (surjPart T) (naiveRHLRun (surjPart T) st k)).1 := by
    simp [surjClosure, hwf, k]
  have hrun : ∀ n, (naiveRHLRun (surjPart T) st n).WellFormed ∧
      Evolves st (naiveRHLRun (surjPart T) st n) ∧
      (∀ s, ((naiveRHLRun (surjPart T) st n).uf s).size = (st.uf s).size) := by
    intro n
    induction n with
    | zero => exact ⟨hwf, Evolves.refl st, fun _ ↦ rfl⟩
    | succ n ih =>
      have hs := naiveRHLStep_spec (surjPart T) (naiveRHLRun (surjPart T) st n) ih.1
      have hsz := naiveRHLStep_surjective_size_eq (surjPart T) hsurj _ ih.1
      exact ⟨((FinRHLState.isCanonical_iff _).mp hs.1).1, ih.2.1.trans hs.2.1,
        fun s ↦ (hsz s).trans (ih.2.2 s)⟩
  have hstr : IsStrongTheory (surjPart T) := surjective_theory_isStrong (surjPart T) hsurj
  obtain ⟨hev_f, hfree⟩ :=
    naiveRHL_terminating_stronglyFree (surjPart T) hstr st hwf k hstop
  have hks := naiveRHLStep_spec (surjPart T) (naiveRHLRun (surjPart T) st k) (hrun k).1
  have hksz := naiveRHLStep_surjective_size_eq (surjPart T) hsurj _ (hrun k).1
  rw [hdef]
  refine ⟨hks.1, (hrun k).2.1.trans hks.2.1, fun s ↦ (hksz s).trans ((hrun k).2.2 s),
    hks.2.2.1 hstop, fun hev N hN h ↦ ?_⟩
  have hN_surj : SatisfiesTheory N (surjPart T) := by
    rw [satisfiesTheory_iff]
    intro seq hseq
    exact (satisfiesTheory_iff _ _).mp hN seq (mem_surjPart_iff.mp hseq).1
  have heq_ev : hev = hev_f := Subsingleton.elim _ _
  rw [heq_ev]
  exact ((isStronglyFree_iff _ _ _ _).mp hfree).2 N hN_surj h

/-- Specification of `stratifiedRHLStep`: preserves canonicality, evolves monotonically, implies
full satisfaction of `T` upon fixpoint (`changed = false`), and extends homomorphisms into any
`N ⊨ T` (uniquely when `T` is strong) (`main.tex:421-425`). -/
theorem stratifiedRHLStep_spec {sig : RHLSignature.{0, 0}}
    (T : List (RHLSequent sig)) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    [Finite sig.Sorts] [Finite sig.Rels] (st : FinRHLState sig) (hwf : st.WellFormed) :
    (stratifiedRHLStep T st).1.IsCanonical ∧ Evolves st (stratifiedRHLStep T st).1 ∧
    ((stratifiedRHLStep T st).2 = false →
      SatisfiesTheory (stratifiedRHLStep T st).1.toRHLStructure T) ∧
    ∀ (hev : Evolves st (stratifiedRHLStep T st).1) (N : RHLStructure.{0, 0, 0} sig),
      SatisfiesTheory N T →
      ∀ (h : RHLHom st.toRHLStructure N),
        (∃ h' : RHLHom (stratifiedRHLStep T st).1.toRHLStructure N, h'.comp hev.toHom = h) ∧
        (IsStrongTheory.{0, 0, 0} T →
          ∀ h₁ h₂ : RHLHom (stratifiedRHLStep T st).1.toRHLStructure N,
            h₁.comp hev.toHom = h → h₂.comp hev.toHom = h → h₁ = h₂) := by
  have hc := surjClosure_spec T st hwf
  have hc_wf : (surjClosure T st).WellFormed := ((FinRHLState.isCanonical_iff _).mp hc.1).1
  have hns := naiveRHLStep_spec (nonSurjPart T) (surjClosure T st) hc_wf
  refine ⟨hns.1, hc.2.1.trans hns.2.1, fun hstop ↦ ?_, fun hev N hN h ↦ ?_⟩
  · have hns_sat := hns.2.2.1 hstop
    have hst_eq : (stratifiedRHLStep T st).1 = surjClosure T st := by
      have hfold_eq : ∀ (seq : RHLSequent sig) (ms : List (Fin seq.nPrem → ℕ))
          (cur : FinRHLState sig) (b : Bool),
          (ms.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin seq.nPrem → ℕ) ↦
            let m := applyConclusionMatch acc'.1 seq ρ; (m.1, acc'.2 || m.2)) (cur, b)).2 = false →
          (ms.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin seq.nPrem → ℕ) ↦
            let m := applyConclusionMatch acc'.1 seq ρ; (m.1, acc'.2 || m.2)) (cur, b)).1 = cur ∧
            b = false := by
        intro seq ms
        induction ms with
        | nil => intro cur b hb; exact ⟨rfl, hb⟩
        | cons ρ rest ih =>
          intro cur b hb
          simp only [List.foldl_cons] at hb ⊢
          obtain ⟨h1, h2⟩ := ih _ _ hb
          have hbm := Bool.or_eq_false_iff.mp h2
          have hm1 : (applyConclusionMatch cur seq ρ).1 = cur :=
            (applyConclusionMatch_eq_of_snd_false cur hbm.2).1
          exact ⟨h1.trans hm1, hbm.1⟩
      have houter_eq : ∀ (items : List (Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)))
          (cur : FinRHLState sig) (b : Bool),
          (items.foldl (fun (acc : FinRHLState sig × Bool)
              (item : Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)) ↦
            item.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
              let m := applyConclusionMatch acc'.1 item.1 ρ; (m.1, acc'.2 || m.2)) acc)
            (cur, b)).2 = false →
          (items.foldl (fun (acc : FinRHLState sig × Bool)
              (item : Σ seq : RHLSequent sig, List (Fin seq.nPrem → ℕ)) ↦
            item.2.foldl (fun (acc' : FinRHLState sig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
              let m := applyConclusionMatch acc'.1 item.1 ρ; (m.1, acc'.2 || m.2)) acc)
            (cur, b)).1 = cur ∧ b = false := by
        intro items
        induction items with
        | nil => intro cur b hb; exact ⟨rfl, hb⟩
        | cons it rest ih =>
          intro cur b hb
          simp only [List.foldl_cons] at hb ⊢
          obtain ⟨h1, h2⟩ := ih _ _ hb
          obtain ⟨h3, h4⟩ := hfold_eq it.1 it.2 cur b h2
          exact ⟨h1.trans h3, h4⟩
      rw [stratifiedRHLStep_snd, naiveRHLStep_snd] at hstop
      have heq_pre := (houter_eq _ (surjClosure T st) false hstop).1
      rw [stratifiedRHLStep_fst, naiveRHLStep_fst, heq_pre]
      exact FinRHLState.normalize_eq_self_of_isCanonical hc.1
    rw [satisfiesTheory_iff]
    intro seq hseq
    by_cases hs : seq.IsSurjective
    · rw [hst_eq]
      exact (satisfiesTheory_iff _ _).mp hc.2.2.2.1 seq (mem_surjPart_iff.mpr ⟨hseq, hs⟩)
    · exact (satisfiesTheory_iff _ _).mp hns_sat seq (mem_nonSurjPart_iff.mpr ⟨hseq, hs⟩)
  · dsimp only [stratifiedRHLStep] at hev ⊢
    obtain ⟨h₁, hh₁, hh₁_uniq⟩ := hc.2.2.2.2 hc.2.1 N hN h
    obtain ⟨⟨h₂, hh₂⟩, huniq₂⟩ :=
      naiveRHLStep_sub_hom_ext T (nonSurjPart T) (fun s hs ↦ (mem_nonSurjPart_iff.mp hs).1)
        (surjClosure T st) hc_wf hns.2.1 N hN h₁
    have hev_eq : hev = hc.2.1.trans hns.2.1 := Subsingleton.elim _ _
    refine ⟨⟨h₂, by rw [hev_eq, Evolves.toHom_trans hc.2.1 hns.2.1, ← RHLHom.comp_assoc,
      hh₂, hh₁]⟩, fun hstr g₁ g₂ eg₁ eg₂ ↦ ?_⟩
    rw [hev_eq, Evolves.toHom_trans hc.2.1 hns.2.1, ← RHLHom.comp_assoc] at eg₁ eg₂
    have hmid₁ := hh₁_uniq (g₁.comp hns.2.1.toHom) eg₁
    have hmid₂ := hh₁_uniq (g₂.comp hns.2.1.toHom) eg₂
    exact huniq₂ hstr g₁ g₂ hmid₁ hmid₂

/-- Soundness of terminating stratified RHL evaluation: if outer iteration `k` terminates with
`changed = false`, the resulting state is a weakly free model of `T` over `st₀`
(`main.tex:421-425`). -/
theorem stratifiedRHL_terminating_weaklyFree {sig : RHLSignature.{0, 0}}
    (T : List (RHLSequent sig)) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    [Finite sig.Sorts] [Finite sig.Rels] (st₀ : FinRHLState sig) (hwf : st₀.WellFormed)
    (k : ℕ) (hstop : (stratifiedRHLStep T (stratifiedRHLRun T st₀ k)).2 = false) :
    ∃ hev : Evolves st₀ (stratifiedRHLRun T st₀ (k + 1)),
      IsWeaklyFree.{0, 0, 0, 0, 0} T st₀.toRHLStructure
        (stratifiedRHLRun T st₀ (k + 1)).toRHLStructure hev.toHom := by
  have hind : ∀ n, (stratifiedRHLRun T st₀ n).WellFormed ∧
      ∃ hev : Evolves st₀ (stratifiedRHLRun T st₀ n),
        ∀ (N : RHLStructure.{0, 0, 0} sig), SatisfiesTheory N T →
          ∀ (f : RHLHom st₀.toRHLStructure N),
            ∃ g : RHLHom (stratifiedRHLRun T st₀ n).toRHLStructure N, g.comp hev.toHom = f := by
    intro n
    induction n with
    | zero =>
      dsimp only [stratifiedRHLRun]
      exact ⟨hwf, Evolves.refl st₀, fun _ _ f ↦
        ⟨f, by rw [Evolves.toHom_refl, RHLHom.comp_id]⟩⟩
    | succ n ih =>
      dsimp only [stratifiedRHLRun]
      obtain ⟨hwfn, hevn, hextn⟩ := ih
      have hs := stratifiedRHLStep_spec T (stratifiedRHLRun T st₀ n) hwfn
      refine ⟨((FinRHLState.isCanonical_iff _).mp hs.1).1, hevn.trans hs.2.1, fun N hN f ↦ ?_⟩
      obtain ⟨gn, hgn⟩ := hextn N hN f
      obtain ⟨⟨g', hg'⟩, _⟩ := hs.2.2.2 hs.2.1 N hN gn
      exact ⟨g', by rw [Evolves.toHom_trans hevn hs.2.1, ← RHLHom.comp_assoc, hg', hgn]⟩
  dsimp only [stratifiedRHLRun]
  obtain ⟨hwfk, hevk, hextk⟩ := hind k
  have hs := stratifiedRHLStep_spec T (stratifiedRHLRun T st₀ k) hwfk
  refine ⟨hevk.trans hs.2.1, (isWeaklyFree_iff _ _ _ _).mpr ⟨hs.2.2.1 hstop, fun N hN f ↦ ?_⟩⟩
  obtain ⟨gk, hgk⟩ := hextk N hN f
  obtain ⟨⟨g', hg'⟩, _⟩ := hs.2.2.2 hs.2.1 N hN gk
  exact ⟨g', by rw [Evolves.toHom_trans hevk hs.2.1, ← RHLHom.comp_assoc, hg', hgk]⟩

/-- For any strong theory `T`, terminating stratified RHL evaluation computes a strongly free
model of `T` over `st₀` (`main.tex:421-425`). -/
theorem stratifiedRHL_terminating_stronglyFree {sig : RHLSignature.{0, 0}}
    (T : List (RHLSequent sig)) [DecidableEq sig.Sorts] [DecidableEq sig.Rels]
    [Finite sig.Sorts] [Finite sig.Rels] (hstrong : IsStrongTheory.{0, 0, 0} T)
    (st₀ : FinRHLState sig) (hwf : st₀.WellFormed) (k : ℕ)
    (hstop : (stratifiedRHLStep T (stratifiedRHLRun T st₀ k)).2 = false) :
    ∃ hev : Evolves st₀ (stratifiedRHLRun T st₀ (k + 1)),
      IsStronglyFree.{0, 0, 0, 0, 0} T st₀.toRHLStructure
        (stratifiedRHLRun T st₀ (k + 1)).toRHLStructure hev.toHom := by
  have hind : ∀ n, (stratifiedRHLRun T st₀ n).WellFormed ∧
      ∃ hev : Evolves st₀ (stratifiedRHLRun T st₀ n),
        ∀ (N : RHLStructure.{0, 0, 0} sig), SatisfiesTheory N T →
          ∀ (f : RHLHom st₀.toRHLStructure N),
            ∃! g : RHLHom (stratifiedRHLRun T st₀ n).toRHLStructure N, g.comp hev.toHom = f := by
    intro n
    induction n with
    | zero =>
      dsimp only [stratifiedRHLRun]
      refine ⟨hwf, Evolves.refl st₀, fun _ _ f ↦
        ⟨f, by dsimp only; rw [Evolves.toHom_refl, RHLHom.comp_id],
        fun g hg ↦ by dsimp only at hg; rwa [Evolves.toHom_refl, RHLHom.comp_id] at hg⟩⟩
    | succ n ih =>
      dsimp only [stratifiedRHLRun]
      obtain ⟨hwfn, hevn, hextn⟩ := ih
      have hs := stratifiedRHLStep_spec T (stratifiedRHLRun T st₀ n) hwfn
      refine ⟨((FinRHLState.isCanonical_iff _).mp hs.1).1, hevn.trans hs.2.1, fun N hN f ↦ ?_⟩
      obtain ⟨gn, hgn, hgn_uniq⟩ := hextn N hN f
      obtain ⟨⟨g', hg'⟩, huniq'⟩ := hs.2.2.2 hs.2.1 N hN gn
      refine ⟨g', by dsimp only; rw [Evolves.toHom_trans hevn hs.2.1, ← RHLHom.comp_assoc,
        hg', hgn], fun g hg ↦ ?_⟩
      dsimp only at hg
      rw [Evolves.toHom_trans hevn hs.2.1, ← RHLHom.comp_assoc] at hg
      have hmid := hgn_uniq (g.comp hs.2.1.toHom) hg
      exact huniq' hstrong g g' hmid hg'
  dsimp only [stratifiedRHLRun]
  obtain ⟨hwfk, hevk, hextk⟩ := hind k
  have hs := stratifiedRHLStep_spec T (stratifiedRHLRun T st₀ k) hwfk
  refine ⟨hevk.trans hs.2.1, (isStronglyFree_iff _ _ _ _).mpr ⟨hs.2.2.1 hstop, fun N hN f ↦ ?_⟩⟩
  obtain ⟨gk, hgk, hgk_uniq⟩ := hextk N hN f
  obtain ⟨⟨g', hg'⟩, huniq'⟩ := hs.2.2.2 hs.2.1 N hN gk
  refine ⟨g', by dsimp only; rw [Evolves.toHom_trans hevk hs.2.1, ← RHLHom.comp_assoc,
    hg', hgk], fun g hg ↦ ?_⟩
  dsimp only at hg
  rw [Evolves.toHom_trans hevk hs.2.1, ← RHLHom.comp_assoc] at hg
  have hmid := hgk_uniq (g.comp hs.2.1.toHom) hg
  exact huniq' hstrong g g' hmid hg'

/-! ### The retraction theory `f : A ⇄ B : g`, `g(f(x)) = x` (`main.tex:375-425`) -/

/-- The two sorts `A` and `B` of the retraction theory (`main.tex:375`). -/
inductive RetractSort : Type
  | A
  | B
  deriving DecidableEq

/-- `Fintype` instance for `RetractSort`. -/
instance instFintypeRetractSort : Fintype RetractSort where
  elems := {.A, .B}
  complete := fun x ↦ by cases x <;> simp

/-- The two binary graph relations `f : A × B` and `g : B × A` of the retraction theory
(`main.tex:375`). -/
inductive RetractRel : Type
  | f
  | g
  deriving DecidableEq

/-- `Fintype` instance for `RetractRel`. -/
instance instFintypeRetractRel : Fintype RetractRel where
  elems := {.f, .g}
  complete := fun x ↦ by cases x <;> simp

/-- Signature of the retraction theory `f : A ⇄ B : g` (`main.tex:375`). -/
abbrev retractSig : RHLSignature.{0, 0} where
  Sorts := RetractSort
  Rels := RetractRel
  arity
    | .f => [.A, .B]
    | .g => [.B, .A]

/-- Construct a length-2 numerical tuple `(x, y)` cleanly. -/
@[expose]
def pair2 (x y : ℕ) : Fin 2 → ℕ :=
  fun i ↦ if i.1 = 0 then x else y

/-- Extensionality for `pair2`. -/
theorem pair2_ext {x₁ y₁ x₂ y₂ : ℕ} (h : pair2 x₁ y₁ = pair2 x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨congrFun h ⟨0, by decide⟩, congrFun h ⟨1, by decide⟩⟩

/-- First coordinate of `pair2`. -/
theorem pair2_zero (x y : ℕ) : pair2 x y ⟨0, by decide⟩ = x := rfl

/-- Second coordinate of `pair2`. -/
theorem pair2_one (x y : ℕ) : pair2 x y ⟨1, by decide⟩ = y := rfl

/-- Axiom 1 (`main.tex:379`): `x : A ⟹ ∃ y : B, f(x, y)` (totality of `f`). -/
abbrev retractFTotal : RHLSequent retractSig where
  nPrem := 1
  premSort _ := .A
  premise := [.sort 0]
  nExt := 1
  extSort _ := .B
  conclusion := [.rel .f (fun i ↦ if i.1 = 0 then .inl 0 else .inr 0) (fun i ↦ by
    rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]

/-- Axiom 2 (`main.tex:382`): `y : B ⟹ ∃ x : A, g(y, x)` (totality of `g`). -/
abbrev retractGTotal : RHLSequent retractSig where
  nPrem := 1
  premSort _ := .B
  premise := [.sort 0]
  nExt := 1
  extSort _ := .A
  conclusion := [.rel .g (fun i ↦ if i.1 = 0 then .inl 0 else .inr 0) (fun i ↦ by
    rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]

/-- Axiom 3 (`main.tex:385, 388`): `f(x, y) ⟹ g(y, x)` (surjective retraction axiom). -/
abbrev retractAx : RHLSequent retractSig where
  nPrem := 2
  premSort i := if i.1 = 0 then .A else .B
  premise := [.rel .f (fun i ↦ i) (fun i ↦ by
    rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion := [.rel .g (fun i ↦ if i.1 = 0 then .inl ⟨1, by decide⟩ else .inl ⟨0, by decide⟩)
    (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]

/-- Implicit functionality axiom for `f`: `f(x, y₁) ∧ f(x, y₂) ⟹ y₁ = y₂` (`main.tex:391, 412`). -/
abbrev retractFFunc : RHLSequent retractSig where
  nPrem := 3
  premSort i := if i.1 = 0 then .A else .B
  premise :=
    [.rel .f (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl),
     .rel .f (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion := [.eq (.inl ⟨1, by decide⟩) (.inl ⟨2, by decide⟩) rfl]

/-- Implicit functionality axiom for `g`: `g(y, x₁) ∧ g(y, x₂) ⟹ x₁ = x₂` (`main.tex:391, 408`). -/
abbrev retractGFunc : RHLSequent retractSig where
  nPrem := 3
  premSort i := if i.1 = 0 then .B else .A
  premise :=
    [.rel .g (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl),
     .rel .g (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]
  nExt := 0
  extSort := Fin.elim0
  conclusion := [.eq (.inl ⟨1, by decide⟩) (.inl ⟨2, by decide⟩) rfl]

/-- The lowered RHL retraction theory (`main.tex:375-389`). -/
@[expose]
def retractTheory : List (RHLSequent retractSig) :=
  [retractFTotal, retractGTotal, retractAx, retractFFunc, retractGFunc]

/-- Membership characterization for `retractTheory`. -/
theorem mem_retractTheory_iff (seq : RHLSequent retractSig) :
    seq ∈ retractTheory ↔
      seq = retractFTotal ∨ seq = retractGTotal ∨ seq = retractAx ∨
      seq = retractFFunc ∨ seq = retractGFunc := by
  change seq ∈ [retractFTotal, retractGTotal, retractAx, retractFFunc, retractGFunc] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false]

/-- Mapping over `retractTheory` produces the five mapped sequents in order. -/
theorem retractTheory_map {β : Type*} (f : RHLSequent retractSig → β) :
    retractTheory.map f =
      [f retractFTotal, f retractGTotal, f retractAx, f retractFFunc, f retractGFunc] := rfl

/-- Membership characterization for the premise of `retractFFunc`. -/
theorem mem_retractFFunc_premise_iff (a : RHLAtom retractSig retractFFunc.premSort) :
    a ∈ retractFFunc.premise ↔
      a = .rel .f (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
        (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl) ∨
      a = .rel .f (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩)
        (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl) := by
  simp only [retractFFunc, List.mem_cons, List.not_mem_nil, or_false]

/-- Membership characterization for the premise of `retractGFunc`. -/
theorem mem_retractGFunc_premise_iff (a : RHLAtom retractSig retractGFunc.premSort) :
    a ∈ retractGFunc.premise ↔
      a = .rel .g (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)
        (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl) ∨
      a = .rel .g (fun i ↦ if i.1 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩)
        (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl) := by
  simp only [retractGFunc, List.mem_cons, List.not_mem_nil, or_false]

/-- Action of `applyConclusionMatch` for `retractFTotal` when no canonical witness exists. -/
theorem applyConclusionMatch_retractFTotal_of_not_ext {st : FinRHLState retractSig}
    {ρ : Fin 1 → ℕ} (hno : ¬ HasCanonExtension st retractFTotal ρ) :
    applyConclusionMatch st retractFTotal ρ =
      ({ uf := fun s ↦ if s = .B then (st.uf .B).push else st.uf s
         rels := fun r ↦ match r with
           | .f => insert (pair2 (ρ 0) (st.uf .B).size) (st.rels .f)
           | .g => st.rels .g }, true) := by
  rw [applyConclusionMatch_of_not_hasCanonExtension hno]
  congr 1
  simp only [pushFreshVars_one, retractFTotal, applyConclusionAtoms_cons, applyConclusionAtoms_nil,
    applyConclusionAtom_rel]
  congr 1
  · funext s; cases s <;> rfl
  · funext r; cases r
    · simp only [↓reduceDIte]
      congr 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
    · simp only [reduceCtorEq, ↓reduceDIte]

/-- Action of `applyConclusionMatch` for `retractGTotal` when no canonical witness exists. -/
theorem applyConclusionMatch_retractGTotal_of_not_ext {st : FinRHLState retractSig}
    {ρ : Fin 1 → ℕ} (hno : ¬ HasCanonExtension st retractGTotal ρ) :
    applyConclusionMatch st retractGTotal ρ =
      ({ uf := fun s ↦ if s = .A then (st.uf .A).push else st.uf s
         rels := fun r ↦ match r with
           | .f => st.rels .f
           | .g => insert (pair2 (ρ 0) (st.uf .A).size) (st.rels .g) }, true) := by
  rw [applyConclusionMatch_of_not_hasCanonExtension hno]
  congr 1
  simp only [pushFreshVars_one, retractGTotal, applyConclusionAtoms_cons, applyConclusionAtoms_nil,
    applyConclusionAtom_rel]
  congr 1
  · funext s; cases s <;> rfl
  · funext r; cases r
    · simp only [reduceCtorEq, ↓reduceDIte]
    · simp only [↓reduceDIte]
      congr 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl

/-- Action of `applyConclusionMatch` for `retractAx` when no canonical witness exists. -/
theorem applyConclusionMatch_retractAx_of_not_ext {st : FinRHLState retractSig}
    {ρ : Fin 2 → ℕ} (hno : ¬ HasCanonExtension st retractAx ρ) :
    applyConclusionMatch st retractAx ρ =
      ({ uf := st.uf
         rels := fun r ↦ match r with
           | .f => st.rels .f
           | .g => insert (pair2 (ρ ⟨1, by decide⟩) (ρ ⟨0, by decide⟩)) (st.rels .g) }, true) := by
  rw [applyConclusionMatch_of_not_hasCanonExtension hno]
  congr 1
  simp only [pushFreshVars_nil, retractAx, applyConclusionAtoms_cons, applyConclusionAtoms_nil,
    applyConclusionAtom_rel]
  congr 1
  funext r; cases r
  · simp only [reduceCtorEq, ↓reduceDIte]
  · simp only [↓reduceDIte]
    congr 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl

/-- `retractTheory` is a strong RHL theory (existential witnesses of `f`-totality and
`g`-totality are unique by the functionality axioms `retractFFunc` and `retractGFunc`). -/
theorem retractTheory_isStrong : IsStrongTheory retractTheory := by
  rw [isStrongTheory_iff]
  intro N hN seq hseq ρ _ τ₁ τ₂ hτ₁ hτ₂
  simp only [retractTheory, List.mem_cons, List.not_mem_nil, or_false] at hseq
  rcases hseq with rfl | rfl | rfl | rfl | rfl
  · funext w
    have hw : w = 0 := Subsingleton.elim w 0
    subst hw
    have hf1 := (satisfiesFormula_iff _ _ _).mp hτ₁ _ List.mem_cons_self
    have hf2 := (satisfiesFormula_iff _ _ _).mp hτ₂ _ List.mem_cons_self
    rw [satisfiesAtom_rel] at hf1 hf2
    have hff := (satisfiesTheory_iff _ _).mp hN retractFFunc (by simp [retractTheory])
    let ρf : ∀ i : Fin 3, N.carrier (retractFFunc.premSort i) := fun i ↦
      match i with
      | ⟨0, _⟩ => ρ 0
      | ⟨1, _⟩ => τ₁ 0
      | ⟨2, _⟩ => τ₂ 0
    have hpf : SatisfiesFormula N ρf retractFFunc.premise := by
      rw [satisfiesFormula_iff]
      intro a ha
      simp only [retractFFunc, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [satisfiesAtom_rel]; convert hf1 using 1
        funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
      · rw [satisfiesAtom_rel]; convert hf2 using 1
        funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
    obtain ⟨_, hconc⟩ := (satisfiesSequent_iff _ _).mp hff ρf hpf
    have heq := (satisfiesFormula_iff _ _ _).mp hconc _ List.mem_cons_self
    exact (satisfiesAtom_eq N (combineAssign ρf _) _ _ _).mp heq
  · funext w
    have hw : w = 0 := Subsingleton.elim w 0
    subst hw
    have hg1 := (satisfiesFormula_iff _ _ _).mp hτ₁ _ List.mem_cons_self
    have hg2 := (satisfiesFormula_iff _ _ _).mp hτ₂ _ List.mem_cons_self
    rw [satisfiesAtom_rel] at hg1 hg2
    have hgf := (satisfiesTheory_iff _ _).mp hN retractGFunc (by simp [retractTheory])
    let ρg : ∀ i : Fin 3, N.carrier (retractGFunc.premSort i) := fun i ↦
      match i with
      | ⟨0, _⟩ => ρ 0
      | ⟨1, _⟩ => τ₁ 0
      | ⟨2, _⟩ => τ₂ 0
    have hpg : SatisfiesFormula N ρg retractGFunc.premise := by
      rw [satisfiesFormula_iff]
      intro a ha
      simp only [retractGFunc, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [satisfiesAtom_rel]; convert hg1 using 1
        funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
      · rw [satisfiesAtom_rel]; convert hg2 using 1
        funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
    obtain ⟨_, hconc⟩ := (satisfiesSequent_iff _ _).mp hgf ρg hpg
    have heq := (satisfiesFormula_iff _ _ _).mp hconc _ List.mem_cons_self
    exact (satisfiesAtom_eq N (combineAssign ρg _) _ _ _).mp heq
  · funext w; exact Fin.elim0 w
  · funext w; exact Fin.elim0 w
  · funext w; exact Fin.elim0 w

/-! ### Non-termination of naive RHL evaluation on `retractTheory` (`main.tex:398-416`) -/

/-- Initial finite structure `A = {a₀}, B = ∅` with empty `f` and `g` (`main.tex:399`). -/
@[expose]
def retractInit : FinRHLState retractSig where
  uf
    | .A => Batteries.UnionFind.empty.push
    | .B => Batteries.UnionFind.empty
  rels _ := ∅

/-- Union-find of sort `A` in `retractInit`. -/
theorem retractInit_uf_A : retractInit.uf .A = Batteries.UnionFind.empty.push := rfl

/-- Union-find of sort `B` in `retractInit`. -/
theorem retractInit_uf_B : retractInit.uf .B = Batteries.UnionFind.empty := rfl

/-- Relation sets in `retractInit` are empty. -/
theorem retractInit_rels (r : RetractRel) : retractInit.rels r = ∅ := rfl

/-- `retractInit` is well-formed. -/
theorem retractInit_wellFormed : retractInit.WellFormed := by
  rw [FinRHLState.wellFormed_iff]
  intro r t ht
  exact False.elim (Finset.notMem_empty t ht)


/-- Roots of a union-find after `push`. -/
theorem ufRoots_push_insert (uf : Batteries.UnionFind) :
    ufRoots uf.push = insert uf.size (ufRoots uf) := by
  ext x
  rw [mem_ufRoots, Finset.mem_insert, mem_ufRoots,
    Cslib.DataStructure.DisjointSet.UnionFind.size_push]
  have hpush : uf.push.rootD x = uf.rootD x := Batteries.UnionFind.root_push
  constructor
  · rintro ⟨hlt, hroot⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
    · right
      exact ⟨hlt', hpush.symm.trans hroot⟩
    · exact .inl rfl
  · rintro (rfl | ⟨hlt, hroot⟩)
    · refine ⟨Nat.lt_succ_self _, ?_⟩
      rw [hpush, Batteries.UnionFind.rootD]
      simp
    · exact ⟨Nat.lt_succ_of_lt hlt, hpush.trans hroot⟩

/-- A freshly pushed element is its own canonical root. -/
theorem rootD_push_size (uf : Batteries.UnionFind) :
    uf.push.rootD uf.size = uf.size := by
  rw [Batteries.UnionFind.root_push, Batteries.UnionFind.rootD]
  simp

/-- Normalized image of `pair2` under `retractSig` relation `f`. -/
theorem pair2_normTuple_f (uf : RetractSort → Batteries.UnionFind) (x y : ℕ) :
    FinRHLState.normTuple (sig := retractSig) uf .f (pair2 x y) =
      pair2 ((uf .A).rootD x) ((uf .B).rootD y) := by
  funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl

/-- Normalized image of `pair2` under `retractSig` relation `g`. -/
theorem pair2_normTuple_g (uf : RetractSort → Batteries.UnionFind) (x y : ℕ) :
    FinRHLState.normTuple (sig := retractSig) uf .g (pair2 x y) =
      pair2 ((uf .B).rootD x) ((uf .A).rootD y) := by
  funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl


/-- Matches of `retractFTotal` are the roots of sort `A`. -/
theorem findMatches_retractFTotal {st : FinRHLState retractSig} :
    findMatches st retractFTotal = (ufRoots (st.uf .A)).image (fun a _ ↦ a) := by
  ext ρ
  rw [mem_findMatches_iff, Finset.mem_image]
  constructor
  · rintro ⟨hroots, _⟩
    refine ⟨ρ 0, hroots 0, ?_⟩
    funext v; rw [Subsingleton.elim v 0]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun _ ↦ ha, fun b hb ↦ ?_⟩
    rcases List.mem_singleton.mp hb with rfl
    rw [matchesAtomNat_sort_iff]
    exact (mem_ufRoots.mp ha).1

/-- Matches of `retractGTotal` are the roots of sort `B`. -/
theorem findMatches_retractGTotal {st : FinRHLState retractSig} :
    findMatches st retractGTotal = (ufRoots (st.uf .B)).image (fun b _ ↦ b) := by
  ext ρ
  rw [mem_findMatches_iff, Finset.mem_image]
  constructor
  · rintro ⟨hroots, _⟩
    refine ⟨ρ 0, hroots 0, ?_⟩
    funext v; rw [Subsingleton.elim v 0]
  · rintro ⟨b, hb, rfl⟩
    refine ⟨fun _ ↦ hb, fun a ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl
    rw [matchesAtomNat_sort_iff]
    exact (mem_ufRoots.mp hb).1

/-- Matches of `retractAx` on a canonical state are the tuples in `f`. -/
theorem findMatches_retractAx {st : FinRHLState retractSig} (hcan : st.IsCanonical) :
    findMatches st retractAx = st.rels .f := by
  have hc := (FinRHLState.isCanonical_iff _).mp hcan
  have hwf := (FinRHLState.wellFormed_iff _).mp hc.1
  have hnorm : st.normalize = st := FinRHLState.normalize_eq_self_of_isCanonical hcan
  ext ρ
  rw [mem_findMatches_iff]
  constructor
  · rintro ⟨hroots, hprem⟩
    have hm := hprem _ List.mem_cons_self
    rw [matchesAtomNat_rel_iff, hnorm] at hm
    have hnt : FinRHLState.normTuple st.uf .f ρ = ρ := by
      funext i
      rcases i with ⟨k, hk⟩
      match k with
      | 0 => exact (mem_ufRoots.mp (hroots ⟨0, by decide⟩)).2
      | 1 => exact (mem_ufRoots.mp (hroots ⟨1, by decide⟩)).2
    rwa [hnt] at hm
  · intro hρ
    refine ⟨fun v ↦ ?_, fun a ha ↦ ?_⟩
    · rcases v with ⟨k, hk⟩
      match k with
      | 0 => exact mem_ufRoots.mpr ⟨hwf .f ρ hρ ⟨0, by decide⟩, hc.2 .f ρ hρ ⟨0, by decide⟩⟩
      | 1 => exact mem_ufRoots.mpr ⟨hwf .f ρ hρ ⟨1, by decide⟩, hc.2 .f ρ hρ ⟨1, by decide⟩⟩
    · rcases List.mem_singleton.mp ha with rfl
      rw [matchesAtomNat_rel_iff, hnorm]
      have hnt : FinRHLState.normTuple st.uf .f ρ = ρ := by
        funext i; exact hc.2 .f ρ hρ i
      rwa [hnt]


end Papers.arxiv_2302_05792
