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


public import Papers.arxiv_2302_05792.RetractNonterm
public import Papers.arxiv_2302_05792.Stratified
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Termination of Stratified Evaluation and Finite Free Models of Retractions

Formalizes the termination of stratified RHL evaluation on `retractTheory` (`main.tex:421-425`)
and the existence of finite strongly free models of `retractTheory` over every finite relational
structure (`main.tex:390-395`) from Martin E. Bidlingmaier, *An Evaluation Algorithm for Datalog
with Equality* (`arXiv:2302.05792`).

## Main results

* `stratifiedRHL_retract_terminates`: stratified evaluation terminates in at most 2 outer steps
  on `retractTheory` over every finite well-formed input (`main.tex:421-425`).
* `retractTheory_finite_stronglyFree`: every finite structure over `retractSig` admits a finite
  strongly free model of `retractTheory` (`main.tex:390-395`).
-/

public section

namespace Papers.arxiv_2302_05792

/-! ### Stratified termination on `retractTheory` & finite free models (`main.tex:390-395,
  421-425`) -/

private theorem hasCanonExtension_mono {sig : RHLSignature.{0, 0}}
    {st₁ st₂ : FinRHLState sig} (hev : Evolves st₁ st₂) {seq : RHLSequent sig}
    {ρ : Fin seq.nPrem → ℕ} (hex : HasCanonExtension st₁ seq ρ) :
    HasCanonExtension st₂ seq ρ := by
  rw [hasCanonExtension_iff] at hex ⊢
  obtain ⟨τ, hτr, hτm⟩ := hex
  refine ⟨fun w ↦ (st₂.uf (seq.extSort w)).rootD (τ w), fun w ↦ ?_, fun a ha ↦ ?_⟩
  · have hlt : τ w < (st₂.uf (seq.extSort w)).size :=
      Nat.lt_of_lt_of_le (mem_ufRoots.mp (hτr w)).1 (hev.size_le _)
    exact mem_ufRoots.mpr ⟨Batteries.UnionFind.rootD_lt.mpr hlt, Batteries.UnionFind.rootD_rootD⟩
  · have hm := matchesAtomNat_mono_pub hev (hτm a ha)
    have hroot_eq : ∀ x : Fin seq.nPrem ⊕ Fin seq.nExt,
        (st₂.uf (Sum.elim seq.premSort seq.extSort x)).rootD
          (Sum.elim ρ (fun w ↦ (st₂.uf (seq.extSort w)).rootD (τ w)) x) =
        (st₂.uf (Sum.elim seq.premSort seq.extSort x)).rootD (Sum.elim ρ τ x) := by
      intro x; cases x with
      | inl _ => rfl
      | inr w => exact Batteries.UnionFind.rootD_rootD
    cases a with
    | rel r args hargs =>
      rw [matchesAtomNat_rel_iff] at hm ⊢
      have hfun : FinRHLState.normTuple st₂.uf r
          (fun i ↦ Sum.elim ρ (fun w ↦ (st₂.uf (seq.extSort w)).rootD (τ w)) (args i)) =
          FinRHLState.normTuple st₂.uf r (fun i ↦ Sum.elim ρ τ (args i)) := by
        funext i
        have hi := hroot_eq (args i)
        rwa [hargs i] at hi
      rwa [hfun]
    | eq u v heq =>
      rw [matchesAtomNat_eq_iff] at hm ⊢
      change (st₂.uf _).rootD _ = (st₂.uf _).rootD _
      rw [hroot_eq u]
      have hv := hroot_eq v
      rw [← heq] at hv
      rw [hv]
      exact hm
    | sort v =>
      rw [matchesAtomNat_sort_iff] at hm ⊢
      cases v with
      | inl _ => exact hm
      | inr w => exact Batteries.UnionFind.rootD_lt.mpr hm

private theorem normTuple_mono_mem {sig : RHLSignature.{0, 0}} {st₁ st₂ : FinRHLState sig}
    (hev : Evolves st₁ st₂) {r : sig.Rels} {t : Fin (sig.arity r).length → ℕ}
    (ht : FinRHLState.normTuple st₁.uf r t ∈ st₁.normalize.rels r) :
    FinRHLState.normTuple st₂.uf r t ∈ st₂.normalize.rels r := by
  rcases Finset.mem_image.mp ht with ⟨t₀, ht₀, heq⟩
  have hmem := hev.rels_mono r t₀ ht₀
  have hfun : FinRHLState.normTuple st₂.uf r t₀ = FinRHLState.normTuple st₂.uf r t := by
    funext i
    exact hev.equiv_mono _ _ _ (congrFun heq i)
  rwa [← hfun]

private theorem retractFTotal_apply_cov (st : FinRHLState retractSig) (hwf : st.WellFormed)
    (ρ : Fin 1 → ℕ) (ha : ρ 0 < (st.uf .A).size) :
    (applyConclusionMatch st retractFTotal ρ).1.WellFormed ∧
    Evolves st (applyConclusionMatch st retractFTotal ρ).1 ∧
    (applyConclusionMatch st retractFTotal ρ).1.uf .A = st.uf .A ∧
    (∃ b < ((applyConclusionMatch st retractFTotal ρ).1.uf .B).size,
      FinRHLState.normTuple (applyConclusionMatch st retractFTotal ρ).1.uf .f (pair2 (ρ 0) b) ∈
        (applyConclusionMatch st retractFTotal ρ).1.normalize.rels .f) ∧
    (∀ y, (st.uf .B).size ≤ y → y < ((applyConclusionMatch st retractFTotal ρ).1.uf .B).size →
      ∃ a' < ((applyConclusionMatch st retractFTotal ρ).1.uf .A).size,
        FinRHLState.normTuple (applyConclusionMatch st retractFTotal ρ).1.uf .f (pair2 a' y) ∈
          (applyConclusionMatch st retractFTotal ρ).1.normalize.rels .f) := by
  by_cases hex : HasCanonExtension st retractFTotal ρ
  · rw [applyConclusionMatch_of_hasCanonExtension hex]
    obtain ⟨τ, hτr, hτm⟩ := (hasCanonExtension_iff _ _ _).mp hex
    have h0 := hτm _ List.mem_cons_self
    rw [matchesAtomNat_rel_iff] at h0
    refine ⟨hwf, Evolves.refl st, rfl, ⟨τ 0, (mem_ufRoots.mp (hτr 0)).1, ?_⟩,
      fun y hge hlt ↦ False.elim (Nat.not_lt.mpr hge hlt)⟩
    convert h0 using 1
    funext i; rcases i with ⟨k, hk⟩
    match k with | 0 => rfl | 1 => rfl
  · have hcm := applyConclusionMatch_retractFTotal_of_not_ext hex
    have hspec := applyConclusionMatch_spec retractTheory st hwf retractFTotal
      ((mem_retractTheory_iff _).mpr (.inl rfl)) ρ
      (fun v ↦ by rw [Subsingleton.elim v 0]; exact ha)
      (fun b hb ↦ by
        rcases List.mem_singleton.mp hb with rfl
        rw [matchesAtomNat_sort_iff]; exact ha)
    rw [hcm] at hspec ⊢
    set bNew := (st.uf .B).size
    set st' : FinRHLState retractSig :=
      { uf := fun s ↦ if s = .B then (st.uf .B).push else st.uf s
        rels := fun r ↦ match r with
          | .f => insert (pair2 (ρ 0) bNew) (st.rels .f)
          | .g => st.rels .g }
    have hmem : FinRHLState.normTuple st'.uf .f (pair2 (ρ 0) bNew) ∈ st'.normalize.rels .f := by
      rw [FinRHLState.normalize_rels]
      exact Finset.mem_image.mpr ⟨pair2 (ρ 0) bNew, Finset.mem_insert_self _ _, rfl⟩
    refine ⟨hspec.1, hspec.2.1, rfl,
      ⟨bNew, by
        simp only [↓reduceIte, Cslib.DataStructure.DisjointSet.UnionFind.size_push]
        exact Nat.lt_succ_self _, hmem⟩,
      fun y hge hlt ↦ ?_⟩
    simp only [↓reduceIte, Cslib.DataStructure.DisjointSet.UnionFind.size_push] at hlt
    have hy : y = bNew := by omega
    subst hy
    exact ⟨ρ 0, ha, hmem⟩

private theorem retractGTotal_apply_cov (st : FinRHLState retractSig) (hwf : st.WellFormed)
    (ρ : Fin 1 → ℕ) (hb : ρ 0 < (st.uf .B).size) :
    (applyConclusionMatch st retractGTotal ρ).1.WellFormed ∧
    Evolves st (applyConclusionMatch st retractGTotal ρ).1 ∧
    (applyConclusionMatch st retractGTotal ρ).1.uf .B = st.uf .B ∧
    (∃ a < ((applyConclusionMatch st retractGTotal ρ).1.uf .A).size,
      FinRHLState.normTuple (applyConclusionMatch st retractGTotal ρ).1.uf .g (pair2 (ρ 0) a) ∈
        (applyConclusionMatch st retractGTotal ρ).1.normalize.rels .g) ∧
    (HasCanonExtension st retractGTotal ρ →
      (applyConclusionMatch st retractGTotal ρ).1 = st) := by
  by_cases hex : HasCanonExtension st retractGTotal ρ
  · rw [applyConclusionMatch_of_hasCanonExtension hex]
    obtain ⟨τ, hτr, hτm⟩ := (hasCanonExtension_iff _ _ _).mp hex
    have h0 := hτm _ List.mem_cons_self
    rw [matchesAtomNat_rel_iff] at h0
    refine ⟨hwf, Evolves.refl st, rfl, ⟨τ 0, (mem_ufRoots.mp (hτr 0)).1, ?_⟩, fun _ ↦ rfl⟩
    convert h0 using 1
    funext i; rcases i with ⟨k, hk⟩
    match k with | 0 => rfl | 1 => rfl
  · have hcm := applyConclusionMatch_retractGTotal_of_not_ext hex
    have hspec := applyConclusionMatch_spec retractTheory st hwf retractGTotal
      ((mem_retractTheory_iff _).mpr (.inr (.inl rfl))) ρ
      (fun v ↦ by rw [Subsingleton.elim v 0]; exact hb)
      (fun a ha ↦ by
        rcases List.mem_singleton.mp ha with rfl
        rw [matchesAtomNat_sort_iff]; exact hb)
    rw [hcm] at hspec ⊢
    set aNew := (st.uf .A).size
    set st' : FinRHLState retractSig :=
      { uf := fun s ↦ if s = .A then (st.uf .A).push else st.uf s
        rels := fun r ↦ match r with
          | .f => st.rels .f
          | .g => insert (pair2 (ρ 0) aNew) (st.rels .g) }
    refine ⟨hspec.1, hspec.2.1, rfl,
      ⟨aNew, by
        simp only [↓reduceIte, Cslib.DataStructure.DisjointSet.UnionFind.size_push]
        exact Nat.lt_succ_self _, ?_⟩,
      fun h ↦ False.elim (hex h)⟩
    rw [FinRHLState.normalize_rels]
    exact Finset.mem_image.mpr ⟨pair2 (ρ 0) aNew, Finset.mem_insert_self _ _, rfl⟩

/-- Stratified RHL evaluation terminates on `retractTheory` in at most 2 outer iterations for
every finite well-formed input structure `st₀` (`main.tex:421-425`). -/
theorem stratifiedRHL_retract_terminates (st₀ : FinRHLState retractSig) (hwf₀ : st₀.WellFormed) :
    ∃ k ≤ 2, (stratifiedRHLStep retractTheory (stratifiedRHLRun retractTheory st₀ k)).2 =
      false := by
  have hns_eq : nonSurjPart retractTheory = [retractFTotal, retractGTotal] := rfl
  have hax_mem : retractAx ∈ surjPart retractTheory := by
    rw [mem_surjPart_iff]
    exact ⟨(mem_retractTheory_iff _).mpr (.inr (.inr (.inl rfl))),
      by rw [RHLSequent.isSurjective_iff]⟩
  have hsurj_g_cov : ∀ (st : FinRHLState retractSig), st.WellFormed →
      (∀ b < (st.uf .B).size,
        (∃ a < (st.uf .A).size, FinRHLState.normTuple st.uf .g (pair2 b a) ∈ st.normalize.rels .g) ∨
        (∃ a < (st.uf .A).size,
          FinRHLState.normTuple st.uf .f (pair2 a b) ∈ st.normalize.rels .f)) →
      ∀ b < ((surjClosure retractTheory st).uf .B).size,
        HasCanonExtension (surjClosure retractTheory st) retractGTotal
          (fun _ ↦ ((surjClosure retractTheory st).uf .B).rootD b) := by
    intro st hwf hcov b hb
    have hc := surjClosure_spec retractTheory st hwf
    set sc := surjClosure retractTheory st
    have hb₀ : b < (st.uf .B).size := hc.2.2.1 .B ▸ hb
    rcases hcov b hb₀ with ⟨a, ha, hg⟩ | ⟨a, ha, hf⟩
    · have ha' : a < (sc.uf .A).size := hc.2.2.1 .A ▸ ha
      have hg' := normTuple_mono_mem hc.2.1 hg
      rw [hasCanonExtension_iff]
      refine ⟨fun _ ↦ (sc.uf .A).rootD a,
        fun _ ↦ mem_ufRoots.mpr ⟨Batteries.UnionFind.rootD_lt.mpr ha',
          Batteries.UnionFind.rootD_rootD⟩, fun at' hat' ↦ ?_⟩
      rcases List.mem_singleton.mp hat' with rfl
      rw [matchesAtomNat_rel_iff]
      convert hg' using 1
      funext i; rcases i with ⟨k, hk⟩
      match k with
      | 0 => exact Batteries.UnionFind.rootD_rootD
      | 1 => exact Batteries.UnionFind.rootD_rootD
    · have ha' : a < (sc.uf .A).size := hc.2.2.1 .A ▸ ha
      have hf' := normTuple_mono_mem hc.2.1 hf
      have hsat_ax := (satisfiesTheory_iff _ _).mp hc.2.2.2.1 retractAx hax_mem
      let ρr : ∀ i : Fin 2, sc.toRHLStructure.carrier (retractAx.premSort i) := fun i ↦
        match i with | ⟨0, _⟩ => sc.canonOf .A a ha' | ⟨1, _⟩ => sc.canonOf .B b hb
      have hpr : SatisfiesFormula sc.toRHLStructure ρr retractAx.premise := by
        rw [satisfiesFormula_iff]; intro at' hat'
        rcases List.mem_singleton.mp hat' with rfl
        rw [satisfiesAtom_rel]
        change (fun i ↦ _) ∈ sc.normalize.rels .f
        convert hf' using 1
        funext i; rcases i with ⟨k, hk⟩
        match k with | 0 => rfl | 1 => rfl
      obtain ⟨_, hconc⟩ := (satisfiesSequent_iff _ _).mp hsat_ax ρr hpr
      have hg' := (satisfiesFormula_iff _ _ _).mp hconc _ List.mem_cons_self
      rw [satisfiesAtom_rel] at hg'
      rw [hasCanonExtension_iff]
      refine ⟨fun _ ↦ (sc.uf .A).rootD a,
        fun _ ↦ mem_ufRoots.mpr ⟨Batteries.UnionFind.rootD_lt.mpr ha',
          Batteries.UnionFind.rootD_rootD⟩, fun at' hat' ↦ ?_⟩
      rcases List.mem_singleton.mp hat' with rfl
      rw [matchesAtomNat_rel_iff]
      change (fun i ↦ _) ∈ sc.normalize.rels .g at hg'
      convert hg' using 1
      funext i; rcases i with ⟨k, hk⟩
      match k with
      | 0 => exact Batteries.UnionFind.rootD_rootD
      | 1 => exact Batteries.UnionFind.rootD_rootD
  have hns_step : ∀ (u : FinRHLState retractSig), u.WellFormed →
      (naiveRHLStep (nonSurjPart retractTheory) u).1.WellFormed ∧
      Evolves u (naiveRHLStep (nonSurjPart retractTheory) u).1 ∧
      (∀ a < (u.uf .A).size,
        ∃ b < ((naiveRHLStep (nonSurjPart retractTheory) u).1.uf .B).size,
          FinRHLState.normTuple (naiveRHLStep (nonSurjPart retractTheory) u).1.uf .f (pair2 a b) ∈
            (naiveRHLStep (nonSurjPart retractTheory) u).1.normalize.rels .f) ∧
      (∀ b < ((naiveRHLStep (nonSurjPart retractTheory) u).1.uf .B).size,
        (∃ a < ((naiveRHLStep (nonSurjPart retractTheory) u).1.uf .A).size,
          FinRHLState.normTuple (naiveRHLStep (nonSurjPart retractTheory) u).1.uf .g (pair2 b a) ∈
            (naiveRHLStep (nonSurjPart retractTheory) u).1.normalize.rels .g) ∨
        (∃ a < ((naiveRHLStep (nonSurjPart retractTheory) u).1.uf .A).size,
          FinRHLState.normTuple (naiveRHLStep (nonSurjPart retractTheory) u).1.uf .f (pair2 a b) ∈
            (naiveRHLStep (nonSurjPart retractTheory) u).1.normalize.rels .f)) ∧
      ((∀ b < (u.uf .B).size, HasCanonExtension u retractGTotal (fun _ ↦ (u.uf .B).rootD b)) →
        ((naiveRHLStep (nonSurjPart retractTheory) u).1.uf .A).size = (u.uf .A).size) := by
    intro u hu
    have hfoldF : ∀ (ms : List (Fin 1 → ℕ)),
        (∀ ρ ∈ ms, ρ 0 < (u.uf .A).size) →
        ∀ (cur : FinRHLState retractSig) (b : Bool),
        cur.WellFormed → Evolves u cur → cur.uf .A = u.uf .A →
        (∀ y, (u.uf .B).size ≤ y → y < (cur.uf .B).size →
          ∃ a' < (cur.uf .A).size,
            FinRHLState.normTuple cur.uf .f (pair2 a' y) ∈ cur.normalize.rels .f) →
        (ms.foldl (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
          let m := applyConclusionMatch acc'.1 retractFTotal ρ; (m.1, acc'.2 || m.2)) (cur,
            b)).1.WellFormed ∧
        Evolves cur (ms.foldl (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
          let m := applyConclusionMatch acc'.1 retractFTotal ρ; (m.1, acc'.2 || m.2)) (cur, b)).1 ∧
        (ms.foldl (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
          let m := applyConclusionMatch acc'.1 retractFTotal ρ; (m.1, acc'.2 || m.2)) (cur,
            b)).1.uf .A =
          u.uf .A ∧
        (∀ ρ ∈ ms, ∃ y < ((ms.foldl (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
            let m := applyConclusionMatch acc'.1 retractFTotal ρ; (m.1, acc'.2 || m.2)) (cur,
              b)).1.uf .B).size,
          FinRHLState.normTuple (ms.foldl (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
              let m := applyConclusionMatch acc'.1 retractFTotal ρ; (m.1, acc'.2 || m.2)) (cur,
                b)).1.uf
            .f (pair2 (ρ 0) y) ∈
            (ms.foldl (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
              let m := applyConclusionMatch acc'.1 retractFTotal ρ; (m.1, acc'.2 || m.2)) (cur,
                b)).1.normalize.rels .f) ∧
        (∀ y, (u.uf .B).size ≤ y →
          y < ((ms.foldl (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
            let m := applyConclusionMatch acc'.1 retractFTotal ρ; (m.1, acc'.2 || m.2)) (cur,
              b)).1.uf .B).size →
          ∃ a' < ((ms.foldl (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
              let m := applyConclusionMatch acc'.1 retractFTotal ρ; (m.1, acc'.2 || m.2)) (cur,
                b)).1.uf .A).size,
            FinRHLState.normTuple (ms.foldl (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
                let m := applyConclusionMatch acc'.1 retractFTotal ρ; (m.1, acc'.2 || m.2)) (cur,
                  b)).1.uf
              .f (pair2 a' y) ∈
              (ms.foldl (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
                let m := applyConclusionMatch acc'.1 retractFTotal ρ; (m.1, acc'.2 || m.2)) (cur,
                  b)).1.normalize.rels .f) := by
      intro ms
      induction ms with
      | nil =>
        intro _ cur b hwf hev hufA hnew
        exact ⟨hwf, Evolves.refl cur, hufA, fun _ h ↦ False.elim (List.not_mem_nil h), hnew⟩
      | cons ρ rest ih =>
        intro hms cur b hwf hev hufA hnew
        simp only [List.foldl_cons]
        have hρlt : ρ 0 < (cur.uf .A).size := by rw [hufA]; exact hms ρ List.mem_cons_self
        have hm := retractFTotal_apply_cov cur hwf ρ hρlt
        set m := applyConclusionMatch cur retractFTotal ρ
        have hnew_m : ∀ y, (u.uf .B).size ≤ y → y < (m.1.uf .B).size →
            ∃ a' < (m.1.uf .A).size,
              FinRHLState.normTuple m.1.uf .f (pair2 a' y) ∈ m.1.normalize.rels .f := by
          intro y hge hlt
          by_cases hlt_cur : y < (cur.uf .B).size
          · obtain ⟨a', ha', hfa'⟩ := hnew y hge hlt_cur
            exact ⟨a', Nat.lt_of_lt_of_le ha' (hm.2.1.size_le .A), normTuple_mono_mem hm.2.1 hfa'⟩
          · exact hm.2.2.2.2 y (Nat.le_of_not_lt hlt_cur) hlt
        have hih := ih (fun ρ' hρ' ↦ hms ρ' (List.mem_cons_of_mem _ hρ')) m.1 (b || m.2)
          hm.1 (hev.trans hm.2.1) (hm.2.2.1.trans hufA) hnew_m
        refine ⟨hih.1, hm.2.1.trans hih.2.1, hih.2.2.1, fun ρ' hρ' ↦ ?_, hih.2.2.2.2⟩
        rcases List.mem_cons.mp hρ' with rfl | hρ'
        · obtain ⟨y, hy, hfy⟩ := hm.2.2.2.1
          exact ⟨y, Nat.lt_of_lt_of_le hy (hih.2.1.size_le .B), normTuple_mono_mem hih.2.1 hfy⟩
        · exact hih.2.2.2.1 ρ' hρ'
    have hfoldG : ∀ (ms : List (Fin 1 → ℕ)),
        (∀ ρ ∈ ms, ρ 0 < (u.uf .B).size) →
        ∀ (cur : FinRHLState retractSig) (b : Bool),
        cur.WellFormed → Evolves u cur →
        (ms.foldl (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
          let m := applyConclusionMatch acc'.1 retractGTotal ρ; (m.1, acc'.2 || m.2)) (cur,
            b)).1.WellFormed ∧
        Evolves cur (ms.foldl (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
          let m := applyConclusionMatch acc'.1 retractGTotal ρ; (m.1, acc'.2 || m.2)) (cur, b)).1 ∧
        (ms.foldl (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
          let m := applyConclusionMatch acc'.1 retractGTotal ρ; (m.1, acc'.2 || m.2)) (cur,
            b)).1.uf .B =
          cur.uf .B ∧
        (∀ ρ ∈ ms, ∃ a < ((ms.foldl (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
            let m := applyConclusionMatch acc'.1 retractGTotal ρ; (m.1, acc'.2 || m.2)) (cur,
              b)).1.uf .A).size,
          FinRHLState.normTuple (ms.foldl (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
              let m := applyConclusionMatch acc'.1 retractGTotal ρ; (m.1, acc'.2 || m.2)) (cur,
                b)).1.uf
            .g (pair2 (ρ 0) a) ∈
            (ms.foldl (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
              let m := applyConclusionMatch acc'.1 retractGTotal ρ; (m.1, acc'.2 || m.2)) (cur,
                b)).1.normalize.rels .g) ∧
        ((∀ ρ ∈ ms, HasCanonExtension cur retractGTotal ρ) →
          (ms.foldl (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
            let m := applyConclusionMatch acc'.1 retractGTotal ρ; (m.1, acc'.2 || m.2)) (cur,
              b)).1 = cur) := by
      intro ms
      induction ms with
      | nil =>
        intro _ cur b hwf _
        exact ⟨hwf, Evolves.refl cur, rfl, fun _ h ↦ False.elim (List.not_mem_nil h), fun _ ↦ rfl⟩
      | cons ρ rest ih =>
        intro hms cur b hwf hev
        simp only [List.foldl_cons]
        have hρlt : ρ 0 < (cur.uf .B).size :=
          Nat.lt_of_lt_of_le (hms ρ List.mem_cons_self) (hev.size_le .B)
        have hm := retractGTotal_apply_cov cur hwf ρ hρlt
        set m := applyConclusionMatch cur retractGTotal ρ
        have hih := ih (fun ρ' hρ' ↦ hms ρ' (List.mem_cons_of_mem _ hρ')) m.1 (b || m.2)
          hm.1 (hev.trans hm.2.1)
        refine ⟨hih.1, hm.2.1.trans hih.2.1, hih.2.2.1.trans hm.2.2.1, fun ρ' hρ' ↦ ?_,
          fun hall ↦ ?_⟩
        · rcases List.mem_cons.mp hρ' with rfl | hρ'
          · obtain ⟨a, ha, hga⟩ := hm.2.2.2.1
            exact ⟨a, Nat.lt_of_lt_of_le ha (hih.2.1.size_le .A), normTuple_mono_mem hih.2.1 hga⟩
          · exact hih.2.2.2.1 ρ' hρ'
        · have hm1 : m.1 = cur := hm.2.2.2.2 (hall ρ List.mem_cons_self)
          have hih_eq := hih.2.2.2.2 (fun ρ' hρ' ↦ hm1.symm ▸ hall ρ' (List.mem_cons_of_mem _ hρ'))
          exact hih_eq.trans hm1
    set msF := (findMatches u retractFTotal).toList
    set msG := (findMatches u retractGTotal).toList
    have hmsF : ∀ ρ ∈ msF, ρ 0 < (u.uf .A).size := fun ρ hρ ↦
      (mem_ufRoots.mp (((mem_findMatches_iff u retractFTotal ρ).mp
        (Finset.mem_toList.mp hρ)).1 0)).1
    have hmsG : ∀ ρ ∈ msG, ρ 0 < (u.uf .B).size := fun ρ hρ ↦
      (mem_ufRoots.mp (((mem_findMatches_iff u retractGTotal ρ).mp
        (Finset.mem_toList.mp hρ)).1 0)).1
    have hF := hfoldF msF hmsF u false hu (Evolves.refl u) rfl
      (fun y hge hlt ↦ False.elim (Nat.not_lt.mpr hge hlt))
    set mid := msF.foldl (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
      let m := applyConclusionMatch acc'.1 retractFTotal ρ; (m.1, acc'.2 || m.2)) (u, false)
    have hG := hfoldG msG hmsG mid.1 mid.2 hF.1 hF.2.1
    set fin := msG.foldl (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
      let m := applyConclusionMatch acc'.1 retractGTotal ρ; (m.1, acc'.2 || m.2)) mid
    have hstep_eq : (naiveRHLStep (nonSurjPart retractTheory) u).1 = fin.1.normalize := by
      rw [naiveRHLStep_fst (nonSurjPart retractTheory), hns_eq]
      rfl
    rw [hstep_eq]
    have hev_fin : Evolves u fin.1 := hF.2.1.trans hG.2.1
    have hwf_norm : fin.1.normalize.WellFormed :=
      ((FinRHLState.isCanonical_iff _).mp (FinRHLState.normalize_isCanonical hG.1)).1
    refine ⟨hwf_norm, hev_fin.trans (Evolves.toNormalize fin.1), ?_, ?_, ?_⟩
    · intro a ha
      have hmemF : (fun _ : Fin 1 ↦ (u.uf .A).rootD a) ∈ msF := by
        rw [Finset.mem_toList, findMatches_retractFTotal]
        exact Finset.mem_image.mpr ⟨(u.uf .A).rootD a,
          mem_ufRoots.mpr ⟨Batteries.UnionFind.rootD_lt.mpr ha, Batteries.UnionFind.rootD_rootD⟩,
            rfl⟩
      obtain ⟨y, hy, hfy⟩ := hF.2.2.2.1 _ hmemF
      have hfy' := normTuple_mono_mem hG.2.1 hfy
      refine ⟨y, Nat.lt_of_lt_of_le hy (hG.2.1.size_le .B), ?_⟩
      rw [FinRHLState.normalize_normalize_rels]
      have hnt : FinRHLState.normTuple fin.1.uf .f (pair2 a y) =
          FinRHLState.normTuple fin.1.uf .f (pair2 ((u.uf .A).rootD a) y) := by
        funext i; rcases i with ⟨k, hk⟩
        match k with
        | 0 => exact (hev_fin.equiv_mono .A _ _ Batteries.UnionFind.equiv_rootD).symm
        | 1 => rfl
      change FinRHLState.normTuple fin.1.uf .f (pair2 a y) ∈ fin.1.normalize.rels .f
      rwa [hnt]
    · intro b hb
      change b < (fin.1.uf .B).size at hb
      rw [hG.2.2.1] at hb
      by_cases hb_old : b < (u.uf .B).size
      · left
        have hmemG : (fun _ : Fin 1 ↦ (u.uf .B).rootD b) ∈ msG := by
          rw [Finset.mem_toList, findMatches_retractGTotal]
          exact Finset.mem_image.mpr ⟨(u.uf .B).rootD b,
            mem_ufRoots.mpr ⟨Batteries.UnionFind.rootD_lt.mpr hb_old,
              Batteries.UnionFind.rootD_rootD⟩, rfl⟩
        obtain ⟨a, ha, hga⟩ := hG.2.2.2.1 _ hmemG
        refine ⟨a, ha, ?_⟩
        rw [FinRHLState.normalize_normalize_rels]
        have hnt : FinRHLState.normTuple fin.1.uf .g (pair2 b a) =
            FinRHLState.normTuple fin.1.uf .g (pair2 ((u.uf .B).rootD b) a) := by
          funext i; rcases i with ⟨k, hk⟩
          match k with
          | 0 => exact (hev_fin.equiv_mono .B _ _ Batteries.UnionFind.equiv_rootD).symm
          | 1 => rfl
        change FinRHLState.normTuple fin.1.uf .g (pair2 b a) ∈ fin.1.normalize.rels .g
        rwa [hnt]
      · right
        obtain ⟨a', ha', hfa'⟩ := hF.2.2.2.2 b (Nat.le_of_not_lt hb_old) hb
        have hfa'' := normTuple_mono_mem hG.2.1 hfa'
        refine ⟨a', Nat.lt_of_lt_of_le ha' (hG.2.1.size_le .A), ?_⟩
        rw [FinRHLState.normalize_normalize_rels]
        exact hfa''
    · intro hallG
      have hG_eq : fin.1 = mid.1 := hG.2.2.2.2 (fun ρ hρ ↦ by
        have hρr := mem_ufRoots.mp (((mem_findMatches_iff u retractGTotal ρ).mp
          (Finset.mem_toList.mp hρ)).1 0)
        have hρ_eq : ρ = fun _ ↦ (u.uf .B).rootD (ρ 0) := by
          funext v; rw [Subsingleton.elim v 0, hρr.2]
        rw [hρ_eq]
        exact hasCanonExtension_mono hF.2.1 (hallG (ρ 0) hρr.1))
      change (fin.1.uf .A).size = (u.uf .A).size
      rw [hG_eq, hF.2.2.1]
  -- Now trace 2 outer iterations:
  -- Iteration 0: `st₀ → sc₀ = surjClosure st₀ → st₁ = stratifiedRHLRun 1`
  have hsc0 := surjClosure_spec retractTheory st₀ hwf₀
  have hsc0_wf : (surjClosure retractTheory st₀).WellFormed :=
    ((FinRHLState.isCanonical_iff _).mp hsc0.1).1
  have hns0 := hns_step (surjClosure retractTheory st₀) hsc0_wf
  set st₁ := stratifiedRHLRun retractTheory st₀ 1
  have hwf₁ : st₁.WellFormed := hns0.1
  -- Iteration 1: `st₁ → sc₁ = surjClosure st₁ → st₂ = stratifiedRHLRun 2`
  have hsc1 := surjClosure_spec retractTheory st₁ hwf₁
  have hsc1_wf : (surjClosure retractTheory st₁).WellFormed :=
    ((FinRHLState.isCanonical_iff _).mp hsc1.1).1
  have hsc1_g : ∀ b < ((surjClosure retractTheory st₁).uf .B).size,
      HasCanonExtension (surjClosure retractTheory st₁) retractGTotal
        (fun _ ↦ ((surjClosure retractTheory st₁).uf .B).rootD b) :=
    hsurj_g_cov st₁ hwf₁ hns0.2.2.2.1
  have hns1 := hns_step (surjClosure retractTheory st₁) hsc1_wf
  set st₂ := stratifiedRHLRun retractTheory st₀ 2
  have hwf₂ : st₂.WellFormed := hns1.1
  have hst₂_szA : (st₂.uf .A).size = ((surjClosure retractTheory st₁).uf .A).size :=
    hns1.2.2.2.2 hsc1_g
  -- Iteration 2: `st₂ → sc₂ = surjClosure st₂`: BOTH `retractFTotal` and `retractGTotal` hold!
  have hsc2 := surjClosure_spec retractTheory st₂ hwf₂
  set sc₂ := surjClosure retractTheory st₂
  have hsc2_g : ∀ b < (sc₂.uf .B).size,
      HasCanonExtension sc₂ retractGTotal (fun _ ↦ (sc₂.uf .B).rootD b) :=
    hsurj_g_cov st₂ hwf₂ hns1.2.2.2.1
  have hsc2_f : ∀ a < (sc₂.uf .A).size,
      HasCanonExtension sc₂ retractFTotal (fun _ ↦ (sc₂.uf .A).rootD a) := by
    intro a ha
    have ha' : a < ((surjClosure retractTheory st₁).uf .A).size := by
      rw [← hst₂_szA, ← hsc2.2.2.1 .A]; exact ha
    obtain ⟨b, hb, hfb⟩ := hns1.2.2.1 a ha'
    have hb' : b < (sc₂.uf .B).size := hsc2.2.2.1 .B ▸ hb
    have hfb' := normTuple_mono_mem hsc2.2.1 hfb
    rw [hasCanonExtension_iff]
    refine ⟨fun _ ↦ (sc₂.uf .B).rootD b,
      fun _ ↦ mem_ufRoots.mpr ⟨Batteries.UnionFind.rootD_lt.mpr hb',
        Batteries.UnionFind.rootD_rootD⟩, fun at' hat' ↦ ?_⟩
    rcases List.mem_singleton.mp hat' with rfl
    rw [matchesAtomNat_rel_iff]
    convert hfb' using 1
    funext i; rcases i with ⟨k, hk⟩
    match k with
    | 0 => exact Batteries.UnionFind.rootD_rootD
    | 1 => exact Batteries.UnionFind.rootD_rootD
  -- Therefore `stratifiedRHLStep retractTheory st₂` has `changed = false`!
  refine ⟨2, Nat.le_refl 2, ?_⟩
  have hfold_false : ∀ (items : List (Σ seq : RHLSequent retractSig, List (Fin seq.nPrem → ℕ))),
      (∀ it ∈ items, ∀ ρ ∈ it.2, HasCanonExtension sc₂ it.1 ρ) →
      items.foldl (fun (acc : FinRHLState retractSig × Bool)
          (item : Σ seq : RHLSequent retractSig, List (Fin seq.nPrem → ℕ)) ↦
        item.2.foldl (fun (acc' : FinRHLState retractSig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
          let m := applyConclusionMatch acc'.1 item.1 ρ; (m.1, acc'.2 || m.2)) acc) (sc₂, false) =
        (sc₂, false) := by
    intro items
    induction items with
    | nil => intro _; rfl
    | cons it rest ih =>
      intro hitems
      simp only [List.foldl_cons]
      have hinner : ∀ (ms : List (Fin it.1.nPrem → ℕ)),
          (∀ ρ ∈ ms, HasCanonExtension sc₂ it.1 ρ) →
          ms.foldl (fun (acc' : FinRHLState retractSig × Bool) (ρ : Fin it.1.nPrem → ℕ) ↦
            let m := applyConclusionMatch acc'.1 it.1 ρ; (m.1, acc'.2 || m.2)) (sc₂, false) =
            (sc₂, false) := by
        intro ms
        induction ms with
        | nil => intro _; rfl
        | cons ρ r ih' =>
          intro hms
          simp only [List.foldl_cons]
          have hcm : applyConclusionMatch sc₂ it.1 ρ = (sc₂, false) :=
            applyConclusionMatch_of_hasCanonExtension (hms ρ List.mem_cons_self)
          rw [hcm]
          exact ih' (fun ρ' hρ' ↦ hms ρ' (List.mem_cons_of_mem _ hρ'))
      rw [hinner it.2 (hitems it List.mem_cons_self)]
      exact ih (fun it' hit' ↦ hitems it' (List.mem_cons_of_mem _ hit'))
  have heq := hfold_false
    ((nonSurjPart retractTheory).map fun seq ↦ ⟨seq, (findMatches sc₂ seq).toList⟩)
    (fun it hit ρ hρ ↦ by
      rcases List.mem_map.mp hit with ⟨seq, hseq, rfl⟩
      rw [hns_eq] at hseq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hseq
      rcases hseq with rfl | rfl
      · have hr := mem_ufRoots.mp (((mem_findMatches_iff sc₂ retractFTotal ρ).mp
          (Finset.mem_toList.mp hρ)).1 0)
        have hρ_eq : ρ = fun _ ↦ (sc₂.uf .A).rootD (ρ 0) := by
          funext v; rw [Subsingleton.elim v 0, hr.2]
        rw [hρ_eq]; exact hsc2_f (ρ 0) hr.1
      · have hr := mem_ufRoots.mp (((mem_findMatches_iff sc₂ retractGTotal ρ).mp
          (Finset.mem_toList.mp hρ)).1 0)
        have hρ_eq : ρ = fun _ ↦ (sc₂.uf .B).rootD (ρ 0) := by
          funext v; rw [Subsingleton.elim v 0, hr.2]
        rw [hρ_eq]; exact hsc2_g (ρ 0) hr.1)
  rw [stratifiedRHLStep_snd retractTheory, naiveRHLStep_snd (nonSurjPart retractTheory), heq]

private def pushN : ℕ → Batteries.UnionFind
  | 0 => Batteries.UnionFind.empty
  | n + 1 => (pushN n).push

private theorem pushN_size (n : ℕ) : (pushN n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pushN, Cslib.DataStructure.DisjointSet.UnionFind.size_push, ih]

private theorem pushN_rootD (n x : ℕ) : (pushN n).rootD x = x := by
  induction n with
  | zero => simp [pushN, Batteries.UnionFind.rootD]
  | succ n ih =>
    rw [pushN, Batteries.UnionFind.root_push, ih]

/-- Every finite relational structure `M` over `retractSig` admits a finite strongly free model
of `retractTheory` (`main.tex:390-395`). -/
theorem retractTheory_finite_stronglyFree (M : RHLStructure.{0, 0, 0} retractSig)
    [Finite (M.carrier .A)] [Finite (M.carrier .B)] :
    ∃ (F : RHLStructure.{0, 0, 0} retractSig) (η : RHLHom M F),
      (∀ s, Finite (F.carrier s)) ∧ IsStronglyFree.{0, 0, 0, 0, 0} retractTheory M F η := by
  classical
  have hfin : ∀ s, Fintype (M.carrier s) := fun s ↦ by
    cases s
    · exact Fintype.ofFinite (M.carrier .A)
    · exact Fintype.ofFinite (M.carrier .B)
  let e : ∀ s, M.carrier s ≃ Fin (Fintype.card (M.carrier s)) := fun s ↦
    @Fintype.equivFin (M.carrier s) (hfin s)
  let st₀' : FinRHLState retractSig :=
    { uf := fun s ↦ pushN (Fintype.card (M.carrier s))
      rels := fun r ↦
        (Fintype.piFinset fun i : Fin (retractSig.arity r).length ↦
          Finset.range (Fintype.card (M.carrier (retractSig.arity r)[i]))).filter (fun t ↦
            ∃ (h : ∀ i, t i < Fintype.card (M.carrier (retractSig.arity r)[i])),
              ((fun i ↦ (e _).symm ⟨t i, h i⟩) : Tuple retractSig M.carrier r) ∈ M.interp r) }
  have hwf₀ : st₀'.WellFormed := by
    rw [FinRHLState.wellFormed_iff]
    intro r t ht i
    rw [Finset.mem_filter, Fintype.mem_piFinset] at ht
    rw [pushN_size]
    exact Finset.mem_range.mp (ht.1 i)
  have hiso : RHLIso M st₀'.toRHLStructure := by
    let toH : RHLHom M st₀'.toRHLStructure :=
      { toFun := fun s x ↦ ⟨(e s x).1, by rw [pushN_size]; exact (e s x).2, pushN_rootD _ _⟩
        map_rel := fun r t ht ↦ by
          change (fun i ↦ (e _ (t i)).1) ∈ st₀'.normalize.rels r
          refine Finset.mem_image.mpr ⟨fun i ↦ (e _ (t i)).1, ?_, ?_⟩
          · rw [Finset.mem_filter, Fintype.mem_piFinset]
            refine ⟨fun i ↦ Finset.mem_range.mpr (e _ (t i)).2,
              ⟨fun i ↦ (e _ (t i)).2, ?_⟩⟩
            simpa using ht
          · funext i; exact pushN_rootD _ _ }
    let invH : RHLHom st₀'.toRHLStructure M :=
      { toFun := fun s x ↦ (e s).symm ⟨x.1, Nat.lt_of_lt_of_eq x.2.1 (pushN_size _)⟩
        map_rel := fun r t ht ↦ by
          rcases Finset.mem_image.mp ht with ⟨t₀, ht₀, heq⟩
          rw [Finset.mem_filter] at ht₀
          obtain ⟨hbd, hm⟩ := ht₀.2
          have ht₀_eq : t₀ = fun i ↦ (t i).1 := by
            funext i
            have hi := congrFun heq i
            rw [FinRHLState.normTuple_eval] at hi
            rwa [pushN_rootD] at hi
          convert hm using 1
          funext i
          congr 1
          exact Fin.ext (congrFun ht₀_eq i).symm }
    exact
      { toHom := toH
        invHom := invH
        left_inv := by ext s x; simp [toH, invH]
        right_inv := by ext s x; simp [toH, invH] }
  obtain ⟨k, _, hstop⟩ := stratifiedRHL_retract_terminates st₀' hwf₀
  obtain ⟨hev, hfree⟩ :=
    stratifiedRHL_terminating_stronglyFree retractTheory retractTheory_isStrong st₀' hwf₀ k hstop
  set stF := stratifiedRHLRun retractTheory st₀' (k + 1)
  refine ⟨stF.toRHLStructure, hev.toHom.comp hiso.toHom, fun s ↦ ?_, ?_⟩
  · have : Finite { x : ℕ // x < (stF.uf s).size } :=
      Finite.of_equiv (Fin (stF.uf s).size)
        { toFun := fun i ↦ ⟨i.1, i.2⟩
          invFun := fun x ↦ ⟨x.1, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    exact Finite.of_injective (fun x : stF.toRHLStructure.carrier s ↦
      (⟨x.1, x.2.1⟩ : { x : ℕ // x < (stF.uf s).size }))
      (fun a b hab ↦ Subtype.ext (congrArg (fun p : { x : ℕ // x < (stF.uf s).size } ↦ p.1) hab))
  · rw [isStronglyFree_iff] at hfree ⊢
    refine ⟨hfree.1, fun N hN f ↦ ?_⟩
    obtain ⟨g, hg, hg_uniq⟩ := hfree.2 N hN (f.comp hiso.invHom)
    refine ⟨g, ?_, fun g' hg' ↦ ?_⟩
    · dsimp only
      rw [← RHLHom.comp_assoc, hg, RHLHom.comp_assoc, hiso.left_inv, RHLHom.comp_id]
    · dsimp only at hg'
      apply hg_uniq
      calc g'.comp hev.toHom
          = (g'.comp hev.toHom).comp (RHLHom.id _) := (RHLHom.comp_id _).symm
        _ = (g'.comp hev.toHom).comp (hiso.toHom.comp hiso.invHom) := by rw [hiso.right_inv]
        _ = (g'.comp (hev.toHom.comp hiso.toHom)).comp hiso.invHom := by
            simp only [RHLHom.comp_assoc]
        _ = f.comp hiso.invHom := by rw [hg']

end Papers.arxiv_2302_05792
