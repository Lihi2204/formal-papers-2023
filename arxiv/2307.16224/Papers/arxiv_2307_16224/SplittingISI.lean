module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey R. Chekhlov, Peter V. Danchev, "On
   Abelian Groups Having Isomorphic Proper Strongly Invariant Subgroups", arXiv:2307.16224v1,
   https://arxiv.org/abs/2307.16224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16224.ISICharacterization

/-!
# Direct-Sum Splittings, Mixed ISI-Groups, and Non-Reduced ISI-Groups

This module formalizes the splitting, mixed, divisible, and non-reduced structural theorems for
ISI-groups proved in Subsection 2.1 of Chekhlov and Danchev (`arXiv:2307.16224v1`):

- Direct-sum decomposition $G = A \oplus B$ with $A \ne 0$ fully invariant (Proposition 2.12).
- Classification of mixed ISI-groups as $T \oplus R$ with $T$ an elementary $p$-group and $R$
  a si-simple torsion-free group satisfying $pR \ne R$ (Theorem 2.13).
- Divisible ISI-groups are precisely the torsion-free divisible groups (Proposition 2.20).
- Classification of non-reduced ISI-groups as $D \oplus R$ with $D$ torsion-free divisible and
  $R$ torsion-free with only trivial si-subgroups (Proposition 2.14).

## Main declarations

- `isISI_prod_iff_of_isFullyInvariant`: Proposition 2.12 (`main.tex:355-357`).
- `isISI_iff_of_isMixed`: Theorem 2.13 (`main.tex:371-372`).
- `isISI_iff_isAddTorsionFree_of_isDivisible`: Proposition 2.20 (`main.tex:434-435`).
- `isISI_iff_of_not_isReduced`: Proposition 2.14 (`main.tex:377-378`).

## Source correspondence

- `main.tex` (`arXiv:2307.16224v1`):
  - Subsection 2.1, Proposition 2.12 (`main.tex:355-367`): `isISI_prod_iff_of_isFullyInvariant`
  - Subsection 2.1, Theorem 2.13 (`main.tex:371-375`): `isISI_iff_of_isMixed`
  - Subsection 2.1, Proposition 2.14 (`main.tex:377-381`): `isISI_iff_of_not_isReduced`
  - Subsection 2.1, Proposition 2.20 (`main.tex:434-435`):
    `isISI_iff_isAddTorsionFree_of_isDivisible`

## Formalization Notes

- `isISI_prod_iff_of_isFullyInvariant` makes explicit the paper's tacit nontrivial-summand
  assumption $B \ne 0$ (`hBb : B ≠ ⊥`), and `isISI_iff_of_not_isReduced` handles $R = 0$ via
  triviality of strongly invariant subgroups rather than `IsSISimple` (see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2307_16224

open PaperLib

section SplittingAndMixedAndNonReduced

variable {G : Type*} [AddCommGroup G]

private lemma nontrivial_of_ne_bot {H : AddSubgroup G} (h : H ≠ ⊥) : Nontrivial H := by
  obtain ⟨x, hxH, hx0⟩ : ∃ x ∈ H, x ≠ 0 := by
    by_contra hno
    push Not at hno
    exact h (eq_bot_iff.mpr fun x hx ↦ hno x hx)
  exact ⟨⟨0, ⟨x, hxH⟩, fun h0 ↦ hx0 (congrArg Subtype.val h0).symm⟩⟩

private lemma ne_bot_of_nontrivial {H : AddSubgroup G} (h : Nontrivial H) : H ≠ ⊥ := by
  intro hbot
  obtain ⟨x, hx0⟩ := @exists_ne ↥H h 0
  exact hx0 (Subtype.ext (hbot ▸ x.2))

/-- Helper: in a direct-sum decomposition $G = A \oplus B$ (`IsCompl A B`), if $A$ is fully
invariant in $G$, then $A$ is strongly invariant in $G$ and $\mathrm{Hom}(A, B) = \{0\}$. -/
private lemma isStronglyInvariant_and_hom_eq_zero_of_isCompl {A B : AddSubgroup G}
    (hAB : IsCompl A B) (hA : IsFullyInvariant A) :
    IsStronglyInvariant A ∧ ∀ f : A →+ B, f = 0 := by
  let e : A × B ≃+ G := addProdEquivOfIsCompl hAB
  have hAsi : IsStronglyInvariant A := by
    rw [isStronglyInvariant_iff]
    intro ψ a
    let φ : G →+ G := ψ.comp ((AddMonoidHom.fst A B).comp e.symm.toAddMonoidHom)
    have hφa : φ (a : G) = ψ a := by
      have he : e (a, 0) = (a : G) := by simp [e]
      rw [← he]
      simp [φ]
    exact hφa ▸ (isFullyInvariant_iff A).mp hA φ a.2
  refine ⟨hAsi, fun f ↦ ?_⟩
  ext a
  have hmemA : (f a : G) ∈ A :=
    (isStronglyInvariant_iff A).mp hAsi (B.subtype.comp f) a
  have hmemB : (f a : G) ∈ B := (f a).2
  exact AddSubgroup.mem_bot.mp (hAB.disjoint.le_bot ⟨hmemA, hmemB⟩)

/-- Helper: for $G = A \oplus B$ (`IsCompl A B`), $H \le A$, and $K \le B$, the subgroup
$H \sqcup K \le G$ is isomorphic to $H \times K$. -/
private noncomputable def supAddEquivProdOfIsCompl {A B : AddSubgroup G} (hAB : IsCompl A B)
    (H : AddSubgroup A) (K : AddSubgroup B) :
    (H.map A.subtype ⊔ K.map B.subtype : AddSubgroup G) ≃+ H × K where
  toFun x :=
    let e := addProdEquivOfIsCompl hAB
    let p := e.symm (x : G)
    have hp : p.1 ∈ H ∧ p.2 ∈ K := by
      rcases x with ⟨x, hx⟩
      rcases AddSubgroup.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      rcases AddSubgroup.mem_map.mp ha with ⟨a', ha', rfl⟩
      rcases AddSubgroup.mem_map.mp hb with ⟨b', hb', rfl⟩
      have heq : e (a', b') = (a' : G) + (b' : G) := rfl
      have hsymm : e.symm ((a' : G) + (b' : G)) = (a', b') := by
        rw [← heq, AddEquiv.symm_apply_apply]
      simpa [p, hsymm] using ⟨ha', hb'⟩
    (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
  invFun q :=
    ⟨(q.1.1 : G) + (q.2.1 : G), AddSubgroup.add_mem_sup
      (AddSubgroup.mem_map_of_mem A.subtype q.1.2)
      (AddSubgroup.mem_map_of_mem B.subtype q.2.2)⟩
  left_inv x := by
    ext
    dsimp only
    let e := addProdEquivOfIsCompl hAB
    exact e.apply_symm_apply (x : G)
  right_inv q := by
    ext
    · dsimp only
      let e := addProdEquivOfIsCompl hAB
      have heq : e (q.1.1, q.2.1) = (q.1.1 : G) + (q.2.1 : G) := rfl
      have hsymm : e.symm ((q.1.1 : G) + (q.2.1 : G)) = (q.1.1, q.2.1) := by
        rw [← heq, AddEquiv.symm_apply_apply]
      exact congrArg Subtype.val (congrArg Prod.fst hsymm)
    · dsimp only
      let e := addProdEquivOfIsCompl hAB
      have heq : e (q.1.1, q.2.1) = (q.1.1 : G) + (q.2.1 : G) := rfl
      have hsymm : e.symm ((q.1.1 : G) + (q.2.1 : G)) = (q.1.1, q.2.1) := by
        rw [← heq, AddEquiv.symm_apply_apply]
      exact congrArg Subtype.val (congrArg Prod.snd hsymm)
  map_add' x y := by
    ext <;> simp [map_add]

/-- Proposition 2.12 (`main.tex:355-357`): If $G = A \oplus B$ (`IsCompl A B`), where $A \ne \{0\}$,
$B \ne \{0\}$, and $A$ is fully invariant in $G$, then $G$ is an ISI-group if and only if $A$
and $B$ are si-simple groups such that $\mathrm{Hom}(B, A) \ne \{0\}$. -/
theorem isISI_prod_iff_of_isFullyInvariant {A B : AddSubgroup G} (hAB : IsCompl A B)
    (hAb : A ≠ ⊥) (hBb : B ≠ ⊥) (hAfi : IsFullyInvariant A) :
    IsISI G ↔ IsSISimple A ∧ IsSISimple B ∧ ∃ f : B →+ A, f ≠ 0 := by
  obtain ⟨hAsi, hhomAB⟩ := isStronglyInvariant_and_hom_eq_zero_of_isCompl hAB hAfi
  have : Nontrivial A := nontrivial_of_ne_bot hAb
  have : Nontrivial B := nontrivial_of_ne_bot hBb
  have hAt : A ≠ ⊤ := fun htop ↦ hBb (eq_bot_iff.mpr fun b hb ↦
    hAB.disjoint.le_bot ⟨htop ▸ trivial, hb⟩)
  let e : A × B ≃+ G := addProdEquivOfIsCompl hAB
  let πA : G →+ A := (AddMonoidHom.fst A B).comp e.symm.toAddMonoidHom
  let πB : G →+ B := (AddMonoidHom.snd A B).comp e.symm.toAddMonoidHom
  have hdecomp : ∀ x : G, x = (πA x : G) + (πB x : G) := fun x ↦ (e.apply_symm_apply x).symm
  constructor
  · intro hISI
    have hAsis : IsSISimple A := by
      refine ⟨inferInstance, fun F hFsi ↦ ?_⟩
      by_cases hFb : F = ⊥
      · exact Or.inl hFb
      · right
        let S : AddSubgroup B := aSocle F B
        let U : AddSubgroup G := F.map A.subtype ⊔ S.map B.subtype
        let inclF : F →+ U :=
          { toFun := fun z ↦ ⟨(z.1 : G), AddSubgroup.mem_sup_left ⟨z.1, z.2, rfl⟩⟩
            map_zero' := by ext; rfl
            map_add' := fun _ _ ↦ by ext; rfl }
        let inclS : S →+ U :=
          { toFun := fun z ↦ ⟨(z.1 : G), AddSubgroup.mem_sup_right ⟨z.1, z.2, rfl⟩⟩
            map_zero' := by ext; rfl
            map_add' := fun _ _ ↦ by ext; rfl }
        have hUsi : IsStronglyInvariant U := by
          rw [isStronglyInvariant_iff]
          intro ψ ⟨x, hx⟩
          have hle : U ≤ {y : G | ∃ hy : y ∈ U, ψ ⟨y, hy⟩ ∈ U} := by
            let K : AddSubgroup G :=
              { carrier := {y : G | ∃ hy : y ∈ U, ψ ⟨y, hy⟩ ∈ U}
                zero_mem' := ⟨U.zero_mem, by
                  have h0 : (⟨0, U.zero_mem⟩ : U) = 0 := rfl
                  rw [h0, map_zero]; exact U.zero_mem⟩
                add_mem' := fun {u v} ⟨hu1, hu2⟩ ⟨hv1, hv2⟩ ↦ ⟨U.add_mem hu1 hv1, by
                  have hsub : (⟨u + v, U.add_mem hu1 hv1⟩ : U) = ⟨u, hu1⟩ + ⟨v, hv1⟩ := rfl
                  rw [hsub, map_add]; exact U.add_mem hu2 hv2⟩
                neg_mem' := fun {u} ⟨hu1, hu2⟩ ↦ ⟨U.neg_mem hu1, by
                  have hsub : (⟨-u, U.neg_mem hu1⟩ : U) = -⟨u, hu1⟩ := rfl
                  rw [hsub, map_neg]; exact U.neg_mem hu2⟩ }
            change U ≤ K
            refine sup_le ?_ ?_
            · rintro _ ⟨a, haF, rfl⟩
              refine ⟨AddSubgroup.mem_sup_left ⟨a, haF, rfl⟩, ?_⟩
              have heq_a : (⟨A.subtype a, AddSubgroup.mem_sup_left ⟨a, haF, rfl⟩⟩ : U) =
                  inclF ⟨a, haF⟩ := rfl
              rw [heq_a, hdecomp (ψ (inclF ⟨a, haF⟩))]
              have h1 : πA (ψ (inclF ⟨a, haF⟩)) ∈ F :=
                (isStronglyInvariant_iff F).mp hFsi (πA.comp (ψ.comp inclF)) ⟨a, haF⟩
              have h2 : πB (ψ (inclF ⟨a, haF⟩)) ∈ S :=
                AddSubgroup.mem_iSup_of_mem (πB.comp (ψ.comp inclF)) ⟨⟨a, haF⟩, rfl⟩
              exact AddSubgroup.add_mem_sup ⟨_, h1, rfl⟩ ⟨_, h2, rfl⟩
            · rintro _ ⟨b, hbS, rfl⟩
              refine ⟨AddSubgroup.mem_sup_right ⟨b, hbS, rfl⟩, ?_⟩
              let KS : AddSubgroup B :=
                { carrier := {w : B | ∃ hw : w ∈ S, ψ (inclS ⟨w, hw⟩) ∈ U}
                  zero_mem' := ⟨S.zero_mem, by
                    have h0 : (⟨0, S.zero_mem⟩ : S) = 0 := rfl
                    rw [h0, map_zero, map_zero]; exact U.zero_mem⟩
                  add_mem' := fun {u v} ⟨hu1, hu2⟩ ⟨hv1, hv2⟩ ↦ ⟨S.add_mem hu1 hv1, by
                    have hsub : (⟨u + v, S.add_mem hu1 hv1⟩ : S) = ⟨u, hu1⟩ + ⟨v, hv1⟩ := rfl
                    rw [hsub, map_add, map_add]; exact U.add_mem hu2 hv2⟩
                  neg_mem' := fun {u} ⟨hu1, hu2⟩ ↦ ⟨S.neg_mem hu1, by
                    have hsub : (⟨-u, S.neg_mem hu1⟩ : S) = -⟨u, hu1⟩ := rfl
                    rw [hsub, map_neg, map_neg]; exact U.neg_mem hu2⟩ }
              have hSle : S ≤ KS := by
                refine iSup_le fun f _ ⟨z, hz_eq⟩ ↦ ?_
                subst hz_eq
                have hfz : f z ∈ S := AddSubgroup.mem_iSup_of_mem f ⟨z, rfl⟩
                refine ⟨hfz, ?_⟩
                let fS : F →+ S := f.codRestrict S fun w ↦ AddSubgroup.mem_iSup_of_mem f ⟨w, rfl⟩
                have heq_fS : (⟨f z, hfz⟩ : S) = fS z := rfl
                rw [hdecomp (ψ (inclS ⟨f z, hfz⟩))]
                have h1 : πA (ψ (inclS ⟨f z, hfz⟩)) ∈ F := by
                  rw [heq_fS]
                  exact (isStronglyInvariant_iff F).mp hFsi
                    (πA.comp (ψ.comp (inclS.comp fS))) z
                have h2 : πB (ψ (inclS ⟨f z, hfz⟩)) ∈ S := by
                  rw [heq_fS]
                  exact AddSubgroup.mem_iSup_of_mem (πB.comp (ψ.comp (inclS.comp fS))) ⟨z, rfl⟩
                exact AddSubgroup.add_mem_sup ⟨_, h1, rfl⟩ ⟨_, h2, rfl⟩
              exact (hSle hbS).2
          exact (hle hx).2
        have hUb : U ≠ ⊥ := by
          intro hbot
          apply hFb
          rw [eq_bot_iff]
          intro a ha
          have hmem : (a : G) ∈ U := AddSubgroup.mem_sup_left ⟨a, ha, rfl⟩
          rw [hbot, AddSubgroup.mem_bot] at hmem
          exact Subtype.ext hmem
        by_cases hUt : U = ⊤
        · rw [eq_top_iff]
          intro a _
          have haU : (a : G) ∈ U := hUt ▸ trivial
          rcases AddSubgroup.mem_sup.mp haU with ⟨x₁, hx₁, x₂, hx₂, hsum⟩
          rcases AddSubgroup.mem_map.mp hx₁ with ⟨a', ha'F, rfl⟩
          rcases AddSubgroup.mem_map.mp hx₂ with ⟨b', _, rfl⟩
          have hdiff : (a : G) - (a' : G) = (b' : G) :=
            sub_eq_of_eq_add (by rw [add_comm]; exact hsum.symm)
          have hmemA : (a : G) - (a' : G) ∈ A := A.sub_mem a.2 a'.2
          have h0 : (a : G) - (a' : G) = 0 :=
            AddSubgroup.mem_bot.mp (hAB.disjoint.le_bot ⟨hmemA, hdiff ▸ b'.2⟩)
          have ha_eq : a = a' := Subtype.ext (sub_eq_zero.mp h0)
          exact ha_eq ▸ ha'F
        · have heq1 := hISI.2 A U hAsi hAb hAt hUsi hUb hUt
          have heq2 := hISI.2 U A hUsi hUb hUt hAsi hAb hAt
          have hUA : U = A := le_antisymm
            (le_of_isStronglyInvariant_of_nonempty_addEquiv hAsi heq1)
            (le_of_isStronglyInvariant_of_nonempty_addEquiv hUsi heq2)
          have hSbot : S = ⊥ := by
            rw [eq_bot_iff]
            intro b hbS
            have hbU : (b : G) ∈ U := AddSubgroup.mem_sup_right ⟨b, hbS, rfl⟩
            rw [hUA] at hbU
            exact Subtype.ext (AddSubgroup.mem_bot.mp (hAB.disjoint.le_bot ⟨hbU, b.2⟩))
          have hFU : F.map A.subtype = U := by
            simp [U, hSbot]
          have hFA : F.map A.subtype = A := hFU.trans hUA
          rw [eq_top_iff]
          intro a _
          have ha : (a : G) ∈ F.map A.subtype := by rw [hFA]; exact a.2
          rcases AddSubgroup.mem_map.mp ha with ⟨a', ha', haeq⟩
          exact (Subtype.ext haeq) ▸ ha'
    have hhomBA : ∃ f : B →+ A, f ≠ 0 := by
      by_contra hno
      push Not at hno
      have hBsi : IsStronglyInvariant B := by
        rw [isStronglyInvariant_iff]
        intro ψ b
        have h0 : πA (ψ b) = 0 := DFunLike.congr_fun (hno (πA.comp ψ)) b
        have hdec := hdecomp (ψ b)
        rw [h0, ZeroMemClass.coe_zero, zero_add] at hdec
        exact hdec ▸ (πB (ψ b)).2
      have hBt : B ≠ ⊤ := fun htop ↦ hAb (eq_bot_iff.mpr fun a ha ↦
        hAB.disjoint.le_bot ⟨ha, htop ▸ trivial⟩)
      obtain ⟨eAB⟩ := hISI.2 A B hAsi hAb hAt hBsi hBb hBt
      have heq0 : eAB.toAddMonoidHom = 0 := hhomAB eAB.toAddMonoidHom
      obtain ⟨a, ha0⟩ := exists_ne (0 : A)
      exact ha0 (eAB.injective (by
        have := DFunLike.congr_fun heq0 a
        simpa using this))
    have hBsis : IsSISimple B := by
      refine ⟨inferInstance, fun C hCsi ↦ ?_⟩
      by_cases hCb : C = ⊥
      · exact Or.inl hCb
      · right
        let V : AddSubgroup G := A ⊔ C.map B.subtype
        let inclA : A →+ V :=
          { toFun := fun z ↦ ⟨(z.1 : G), AddSubgroup.mem_sup_left z.2⟩
            map_zero' := by ext; rfl
            map_add' := fun _ _ ↦ by ext; rfl }
        let inclC : C →+ V :=
          { toFun := fun z ↦ ⟨(z.1 : G), AddSubgroup.mem_sup_right ⟨z.1, z.2, rfl⟩⟩
            map_zero' := by ext; rfl
            map_add' := fun _ _ ↦ by ext; rfl }
        have hVsi : IsStronglyInvariant V := by
          rw [isStronglyInvariant_iff]
          intro ψ ⟨x, hx⟩
          let K : AddSubgroup G :=
            { carrier := {y : G | ∃ hy : y ∈ V, ψ ⟨y, hy⟩ ∈ V}
              zero_mem' := ⟨V.zero_mem, by
                have h0 : (⟨0, V.zero_mem⟩ : V) = 0 := rfl
                rw [h0, map_zero]; exact V.zero_mem⟩
              add_mem' := fun {u v} ⟨hu1, hu2⟩ ⟨hv1, hv2⟩ ↦ ⟨V.add_mem hu1 hv1, by
                have hsub : (⟨u + v, V.add_mem hu1 hv1⟩ : V) = ⟨u, hu1⟩ + ⟨v, hv1⟩ := rfl
                rw [hsub, map_add]; exact V.add_mem hu2 hv2⟩
              neg_mem' := fun {u} ⟨hu1, hu2⟩ ↦ ⟨V.neg_mem hu1, by
                have hsub : (⟨-u, V.neg_mem hu1⟩ : V) = -⟨u, hu1⟩ := rfl
                rw [hsub, map_neg]; exact V.neg_mem hu2⟩ }
          have hle : V ≤ K := by
            refine sup_le ?_ ?_
            · intro a ha
              refine ⟨AddSubgroup.mem_sup_left ha, ?_⟩
              have heq_a : (⟨a, AddSubgroup.mem_sup_left ha⟩ : V) = inclA ⟨a, ha⟩ := rfl
              rw [heq_a, hdecomp (ψ (inclA ⟨a, ha⟩))]
              have h2 : πB (ψ (inclA ⟨a, ha⟩)) = 0 :=
                DFunLike.congr_fun (hhomAB (πB.comp (ψ.comp inclA))) ⟨a, ha⟩
              rw [h2, ZeroMemClass.coe_zero, add_zero]
              exact AddSubgroup.mem_sup_left (πA (ψ (inclA ⟨a, ha⟩))).2
            · rintro _ ⟨c, hcC, rfl⟩
              refine ⟨AddSubgroup.mem_sup_right ⟨c, hcC, rfl⟩, ?_⟩
              have heq_c : (⟨B.subtype c, AddSubgroup.mem_sup_right ⟨c, hcC, rfl⟩⟩ : V) =
                  inclC ⟨c, hcC⟩ := rfl
              rw [heq_c, hdecomp (ψ (inclC ⟨c, hcC⟩))]
              have h2 : πB (ψ (inclC ⟨c, hcC⟩)) ∈ C :=
                (isStronglyInvariant_iff C).mp hCsi (πB.comp (ψ.comp inclC)) ⟨c, hcC⟩
              exact AddSubgroup.add_mem_sup (πA (ψ (inclC ⟨c, hcC⟩))).2 ⟨_, h2, rfl⟩
          exact (hle hx).2
        have hVb : V ≠ ⊥ := fun hbot ↦ hAb (eq_bot_iff.mpr fun a ha ↦
          hbot ▸ AddSubgroup.mem_sup_left ha)
        by_cases hVt : V = ⊤
        · rw [eq_top_iff]
          intro b _
          have hbV : (b : G) ∈ V := hVt ▸ trivial
          rcases AddSubgroup.mem_sup.mp hbV with ⟨a, haA, y, hyC, hsum⟩
          rcases AddSubgroup.mem_map.mp hyC with ⟨c, hcC, hceq⟩
          have hsum' : a + (c : G) = (b : G) := by
            change a + y = (b : G) at hsum
            change (c : G) = y at hceq
            rw [hceq]
            exact hsum
          have hdiff : (b : G) - (c : G) = a :=
            sub_eq_of_eq_add hsum'.symm
          have hmemB : (b : G) - (c : G) ∈ B := B.sub_mem b.2 c.2
          have h0 : (b : G) - (c : G) = 0 :=
            AddSubgroup.mem_bot.mp (hAB.disjoint.le_bot ⟨hdiff ▸ haA, hmemB⟩)
          have hbc : b = c := Subtype.ext (sub_eq_zero.mp h0)
          exact hbc ▸ hcC
        · obtain ⟨eAV⟩ := hISI.2 A V hAsi hAb hAt hVsi hVb hVt
          have hV_le : V ≤ (⊤ : AddSubgroup A).map A.subtype ⊔ C.map B.subtype := by
            refine sup_le ?_ le_sup_right
            intro a ha
            exact AddSubgroup.mem_sup_left ⟨⟨a, ha⟩, trivial, rfl⟩
          let projC : V →+ B := C.subtype.comp ((AddMonoidHom.snd (⊤ : AddSubgroup A) C).comp
            ((supAddEquivProdOfIsCompl hAB ⊤ C).toAddMonoidHom.comp
              (AddSubgroup.inclusion hV_le)))
          have hprojC_ne : projC.comp eAV.toAddMonoidHom ≠ 0 := by
            intro h0
            obtain ⟨c, hcC, hc0⟩ : ∃ c ∈ C, c ≠ 0 := by
              by_contra hno; push Not at hno; exact hCb (eq_bot_iff.mpr fun z hz ↦ hno z hz)
            let v : V := inclC ⟨c, hcC⟩
            obtain ⟨a, ha⟩ := eAV.surjective v
            have hv0 : projC v = 0 := by
              rw [← ha]
              exact DFunLike.congr_fun h0 a
            have hv_eq : projC v = c := by
              dsimp [projC, v, inclC]
              let e' := supAddEquivProdOfIsCompl hAB (⊤ : AddSubgroup A) C
              have he'_symm : e'.symm (0, ⟨c, hcC⟩) =
                  ⟨(c : G), AddSubgroup.mem_sup_right ⟨c, hcC, rfl⟩⟩ := by
                ext; simp [e', supAddEquivProdOfIsCompl]
              have he'_val : e' ⟨(c : G), AddSubgroup.mem_sup_right ⟨c, hcC, rfl⟩⟩ =
                  (0, ⟨c, hcC⟩) := by
                rw [← he'_symm, AddEquiv.apply_symm_apply]
              exact congrArg (fun q : (⊤ : AddSubgroup A) × C ↦ (q.2 : B)) he'_val
            exact hc0 (hv_eq.symm.trans hv0)
          exact absurd (hhomAB (projC.comp eAV.toAddMonoidHom)) hprojC_ne
    exact ⟨hAsis, hBsis, hhomBA⟩
  · rintro ⟨hAsis, hBsis, fBA, hfBA⟩
    have hGnt : Nontrivial G := by
      obtain ⟨a, ha0⟩ := exists_ne (0 : A)
      exact ⟨⟨(a : G), 0, Subtype.coe_ne_coe.mpr ha0⟩⟩
    have huniq : ∀ H : AddSubgroup G, IsStronglyInvariant H → H ≠ ⊥ → H ≠ ⊤ → H = A := by
      intro H hHsi hHb hHt
      have hdecompH := eq_sup_inf_of_isFullyInvariant hAB hHsi.isFullyInvariant
      let HA_H : AddSubgroup H := AddSubgroup.comap H.subtype (H ⊓ A)
      let HB_H : AddSubgroup H := AddSubgroup.comap H.subtype (H ⊓ B)
      have hcomplH : IsCompl HA_H HB_H := by
        rw [isCompl_iff]
        refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
        · rw [eq_bot_iff]
          intro ⟨x, hxH⟩ ⟨hxA, hxB⟩
          exact Subtype.ext (AddSubgroup.mem_bot.mp (hAB.disjoint.le_bot ⟨hxA.2, hxB.2⟩))
        · rw [eq_top_iff]
          intro ⟨x, hxH⟩ _
          have hx_sup : x ∈ (H ⊓ A) ⊔ (H ⊓ B) := by rw [← hdecompH]; exact hxH
          rcases AddSubgroup.mem_sup.mp hx_sup with ⟨u, hu, v, hv, rfl⟩
          exact AddSubgroup.mem_sup.mpr ⟨⟨u, hu.1⟩, hu, ⟨v, hv.1⟩, hv, rfl⟩
      let eH := addProdEquivOfIsCompl hcomplH
      let pHA : H →+ HA_H := (AddMonoidHom.fst _ _).comp eH.symm.toAddMonoidHom
      let pHB : H →+ HB_H := (AddMonoidHom.snd _ _).comp eH.symm.toAddMonoidHom
      let HA : AddSubgroup A := AddSubgroup.comap A.subtype (H ⊓ A)
      let HB : AddSubgroup B := AddSubgroup.comap B.subtype (H ⊓ B)
      have hHAsi : IsStronglyInvariant HA := by
        rw [isStronglyInvariant_iff]
        intro ψ ⟨a, ha⟩
        let toHA : HA_H →+ HA :=
          { toFun := fun z ↦ ⟨⟨(z.1 : G), z.2.2⟩, ⟨z.2.1, z.2.2⟩⟩
            map_zero' := by ext; rfl
            map_add' := fun _ _ ↦ by ext; rfl }
        let φ : H →+ G := A.subtype.comp (ψ.comp (toHA.comp pHA))
        have hpHA_a : pHA ⟨(a : G), ha.1⟩ = ⟨⟨(a : G), ha.1⟩, ha⟩ := by
          ext
          have he : eH (⟨⟨(a : G), ha.1⟩, ha⟩, 0) = ⟨(a : G), ha.1⟩ := by
            simp [eH]
          have hs := congrArg eH.symm he
          rw [AddEquiv.symm_apply_apply] at hs
          exact (congrArg (fun q : HA_H × HB_H ↦ (q.1.1 : G)) hs).symm
        have hφa : φ ⟨(a : G), ha.1⟩ = (A.subtype.comp ψ) ⟨a, ha⟩ := by
          change (ψ (toHA (pHA ⟨(a : G), ha.1⟩)) : G) = (ψ ⟨a, ha⟩ : G)
          rw [hpHA_a]
          rfl
        have hmem : φ ⟨(a : G), ha.1⟩ ∈ H :=
          (isStronglyInvariant_iff H).mp hHsi φ ⟨(a : G), ha.1⟩
        rw [hφa] at hmem
        exact ⟨hmem, (ψ ⟨a, ha⟩).2⟩
      have hHBsi : IsStronglyInvariant HB := by
        rw [isStronglyInvariant_iff]
        intro ψ ⟨b, hb⟩
        let toHB : HB_H →+ HB :=
          { toFun := fun z ↦ ⟨⟨(z.1 : G), z.2.2⟩, ⟨z.2.1, z.2.2⟩⟩
            map_zero' := by ext; rfl
            map_add' := fun _ _ ↦ by ext; rfl }
        let φ : H →+ G := B.subtype.comp (ψ.comp (toHB.comp pHB))
        have hpHB_b : pHB ⟨(b : G), hb.1⟩ = ⟨⟨(b : G), hb.1⟩, hb⟩ := by
          ext
          have he : eH (0, ⟨⟨(b : G), hb.1⟩, hb⟩) = ⟨(b : G), hb.1⟩ := by
            simp [eH]
          have hs := congrArg eH.symm he
          rw [AddEquiv.symm_apply_apply] at hs
          exact (congrArg (fun q : HA_H × HB_H ↦ (q.2.1 : G)) hs).symm
        have hφb : φ ⟨(b : G), hb.1⟩ = (B.subtype.comp ψ) ⟨b, hb⟩ := by
          change (ψ (toHB (pHB ⟨(b : G), hb.1⟩)) : G) = (ψ ⟨b, hb⟩ : G)
          rw [hpHB_b]
          rfl
        have hmem : φ ⟨(b : G), hb.1⟩ ∈ H :=
          (isStronglyInvariant_iff H).mp hHsi φ ⟨(b : G), hb.1⟩
        rw [hφb] at hmem
        exact ⟨hmem, (ψ ⟨b, hb⟩).2⟩
      rcases hBsis.2 HB hHBsi with hHBb | hHBt
      · have hHB_eq : H ⊓ B = ⊥ := by
          rw [eq_bot_iff]
          intro x hx
          have hmem : (⟨x, hx.2⟩ : B) ∈ HB := hx
          rw [hHBb, AddSubgroup.mem_bot] at hmem
          exact congrArg Subtype.val hmem
        have hHA_ne_bot : HA ≠ ⊥ := by
          intro hHAb
          apply hHb
          rw [hdecompH, hHB_eq, sup_bot_eq, eq_bot_iff]
          intro x hx
          have hmem : (⟨x, hx.2⟩ : A) ∈ HA := hx
          rw [hHAb, AddSubgroup.mem_bot] at hmem
          exact congrArg Subtype.val hmem
        have hHAt : HA = ⊤ := (hAsis.2 HA hHAsi).resolve_left hHA_ne_bot
        have hHA_eq : H ⊓ A = A := by
          refine le_antisymm inf_le_right fun a ha ↦ ?_
          have hmem : (⟨a, ha⟩ : A) ∈ HA := hHAt ▸ trivial
          exact ⟨hmem.1, ha⟩
        rw [hdecompH, hHA_eq, hHB_eq, sup_bot_eq]
      · exfalso
        have hB_le_H : B ≤ H := by
          intro b hb
          have hmem : (⟨b, hb⟩ : B) ∈ HB := hHBt ▸ trivial
          exact hmem.1
        have hHA_ne_bot : HA ≠ ⊥ := by
          intro hHAb
          apply hfBA
          ext b
          let projB : G →+ B := (AddMonoidHom.snd A B).comp e.symm.toAddMonoidHom
          have hprojB : projB (b : G) = b := by
            ext
            have he : e (0, b) = (b : G) := by simp [e]
            have hs := congrArg e.symm he
            rw [AddEquiv.symm_apply_apply] at hs
            exact (congrArg (fun p : A × B ↦ (p.2 : G)) hs).symm
          let inclB : B →+ H :=
            { toFun := fun z ↦ ⟨(z : G), hB_le_H z.2⟩
              map_zero' := by ext; rfl
              map_add' := fun _ _ ↦ by ext; rfl }
          let ψ : H →+ G := A.subtype.comp (fBA.comp (projB.comp H.subtype))
          have hmem : ψ (inclB b) ∈ H := (isStronglyInvariant_iff H).mp hHsi ψ (inclB b)
          have hval : ψ (inclB b) = (fBA b : G) := by
            change (fBA (projB (b : G)) : G) = (fBA b : G)
            rw [hprojB]
          rw [hval] at hmem
          have hmemHA : fBA b ∈ HA := ⟨hmem, (fBA b).2⟩
          rw [hHAb, AddSubgroup.mem_bot] at hmemHA
          exact congrArg Subtype.val hmemHA
        have hHAt : HA = ⊤ := (hAsis.2 HA hHAsi).resolve_left hHA_ne_bot
        have hA_le_H : A ≤ H := by
          intro a ha
          have hmem : (⟨a, ha⟩ : A) ∈ HA := hHAt ▸ trivial
          exact hmem.1
        apply hHt
        rw [eq_top_iff]
        intro x _
        rw [hdecomp x]
        exact H.add_mem (hA_le_H (πA x).2) (hB_le_H (πB x).2)
    refine ⟨hGnt, fun S₁ S₂ hS₁ h1b h1t hS₂ h2b h2t ↦ ?_⟩
    rw [huniq S₁ hS₁ h1b h1t, huniq S₂ hS₂ h2b h2t]
    exact ⟨AddEquiv.refl _⟩

/-- Theorem 2.13 (`main.tex:371-372`): A mixed group $G$ is an ISI-group if and only if
$G = T \oplus R$ (`IsCompl T R`), where $T$ is a non-zero elementary $p$-group for some prime $p$
and $R$ is a si-simple torsion-free group satisfying $pR \ne R$. -/
theorem isISI_iff_of_isMixed (hmix : IsMixed G) :
    IsISI G ↔ ∃ (p : ℕ) (T R : AddSubgroup G), p.Prime ∧ IsCompl T R ∧
      Nontrivial T ∧ (∀ x : T, p • x = 0) ∧
      IsSISimple R ∧ IsAddTorsionFree R ∧ nsmulSubgroup R p ≠ ⊤ := by
  constructor
  · intro hISI
    have : Nontrivial G := hISI.1
    let T := AddCommGroup.torsion G
    have hTb : T ≠ ⊥ := by
      intro hbot
      apply hmix.2
      refine ⟨fun {n} hn a b _ hab ↦ ?_⟩
      have hsub : n • (a - b) = 0 := by rw [nsmul_sub, hab, sub_self]
      have hmem : a - b ∈ T :=
        isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero hn, hsub⟩
      rw [hbot, AddSubgroup.mem_bot] at hmem
      exact sub_eq_zero.mp hmem
    have hTt : T ≠ ⊤ := by
      intro htop
      apply hmix.1
      intro x
      have hxT : x ∈ T := by rw [htop]; trivial
      exact hxT
    have hTsi : IsStronglyInvariant T := by
      rw [isStronglyInvariant_iff]
      intro ψ ⟨x, hx⟩
      obtain ⟨n, hn, hnx⟩ := hx.exists_nsmul_eq_zero
      exact ψ.isOfFinAddOrder (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, Subtype.ext hnx⟩)
    have hTsis : IsSISimple T := by
      have : Nontrivial T := nontrivial_of_ne_bot hTb
      refine ⟨inferInstance, fun S hSsi ↦ ?_⟩
      by_cases hSb : S = ⊥
      · exact Or.inl hSb
      · right
        let SG : AddSubgroup G := S.map T.subtype
        have hSGsi : IsStronglyInvariant SG := by
          rw [isStronglyInvariant_iff]
          intro ψ ⟨x, hx⟩
          rcases AddSubgroup.mem_map.mp hx with ⟨s, hsS, rfl⟩
          let mapT (z : S) : T :=
            ⟨ψ ⟨(z.1 : G), AddSubgroup.mem_map_of_mem T.subtype z.2⟩, by
              obtain ⟨n, hn, hnz⟩ := z.1.2.exists_nsmul_eq_zero
              exact ψ.isOfFinAddOrder (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
                ⟨n, hn, Subtype.ext hnz⟩)⟩
          let ψ' : S →+ T :=
            { toFun := mapT
              map_zero' := by ext; exact map_zero ψ
              map_add' := fun a b ↦ by
                ext
                exact map_add ψ ⟨(a.1 : G), AddSubgroup.mem_map_of_mem T.subtype a.2⟩
                  ⟨(b.1 : G), AddSubgroup.mem_map_of_mem T.subtype b.2⟩ }
          have hmem : ψ' ⟨s, hsS⟩ ∈ S := (isStronglyInvariant_iff S).mp hSsi ψ' ⟨s, hsS⟩
          exact ⟨ψ' ⟨s, hsS⟩, hmem, rfl⟩
        have hSGb : SG ≠ ⊥ := by
          intro hbot
          apply hSb
          rw [eq_bot_iff]
          intro s hsS
          have hmem : (s : G) ∈ SG := ⟨s, hsS, rfl⟩
          rw [hbot, AddSubgroup.mem_bot] at hmem
          exact Subtype.ext hmem
        have hSGt : SG ≠ ⊤ := by
          intro htop
          apply hTt
          rw [eq_top_iff]
          intro x _
          have hx : x ∈ SG := by rw [htop]; trivial
          rcases AddSubgroup.mem_map.mp hx with ⟨s, _, rfl⟩
          exact s.2
        have heq1 := hISI.2 T SG hTsi hTb hTt hSGsi hSGb hSGt
        have heq2 := hISI.2 SG T hSGsi hSGb hSGt hTsi hTb hTt
        have hSGT : SG = T := le_antisymm
          (le_of_isStronglyInvariant_of_nonempty_addEquiv hTsi heq1)
          (le_of_isStronglyInvariant_of_nonempty_addEquiv hSGsi heq2)
        rw [eq_top_iff]
        intro t _
        have ht : (t : G) ∈ SG := by rw [hSGT]; exact t.2
        rcases AddSubgroup.mem_map.mp ht with ⟨s, hsS, hseq⟩
        exact (Subtype.ext hseq) ▸ hsS
    have hTtor : IsAddTorsion T := fun t ↦ by
      obtain ⟨n, hn, hnt⟩ := t.2.exists_nsmul_eq_zero
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, Subtype.ext hnt⟩
    obtain ⟨p, hp, hTnt, hpT⟩ := (isStronglyISI_iff_of_isAddTorsion hTtor).mp hTsis.isStronglyISI
    let pG := nsmulSubgroup G p
    let mkp : G →+ G ⧸ pG := QuotientAddGroup.mk' pG
    let ι : T →+ G ⧸ pG := mkp.comp T.subtype
    have hι_inj : Function.Injective ι := by
      rw [injective_iff_map_eq_zero]
      intro t ht
      rw [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at ht
      rcases ht with ⟨g, hg⟩
      have hg' : p • g = (t : G) := hg
      have hg_tor : g ∈ T := by
        obtain ⟨m, hm_pos, hmt⟩ := t.2.exists_nsmul_eq_zero
        refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m * p, Nat.mul_pos hm_pos hp.pos, ?_⟩
        rw [mul_nsmul', hg', hmt]
      have ht0 : t = 0 := by
        ext
        rw [← hg']
        have hpt : p • (⟨g, hg_tor⟩ : T) = 0 := hpT ⟨g, hg_tor⟩
        exact congrArg Subtype.val hpt
      exact ht0
    have hpQ : ∀ q : G ⧸ pG, p • q = 0 := by
      intro q
      obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      exact ⟨g, rfl⟩
    have : Fact p.Prime := ⟨hp⟩
    have : Module (ZMod p) (G ⧸ pG) := AddCommGroup.zmodModule hpQ
    have : Module (ZMod p) T := AddCommGroup.zmodModule hpT
    let ιlin : T →ₗ[ZMod p] G ⧸ pG :=
      { toFun := ι
        map_add' := ι.map_add
        map_smul' := fun c t ↦ by
          rw [RingHom.id_apply, ← ZMod.natCast_zmod_val c,
            Nat.cast_smul_eq_nsmul (ZMod p), Nat.cast_smul_eq_nsmul (ZMod p)]
          exact map_nsmul ι c.val t }
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range ιlin)
    let proj := Submodule.projectionOnto (LinearMap.range ιlin) C hC
    let eι := LinearEquiv.ofInjective ιlin hι_inj
    let r : G →+ T := (eι.symm.toLinearMap.comp proj).toAddMonoidHom.comp mkp
    have hr_retract : ∀ t : T, r (t : G) = t := by
      intro t
      have h1 : proj.toFun (ιlin.toFun t) = eι.toFun t :=
        Submodule.projectionOnto_apply_left hC ⟨ιlin.toFun t, ⟨t, rfl⟩⟩
      change eι.symm.toFun (proj.toFun (ιlin.toFun t)) = t
      rw [h1]
      exact eι.symm_apply_apply t
    let R : AddSubgroup G := r.ker
    have hTR : IsCompl T R := by
      rw [isCompl_iff]
      refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
      · rw [eq_bot_iff]
        intro x ⟨hxT, hxR⟩
        have hrx : r x = 0 := hxR
        have hrx' : r (⟨x, hxT⟩ : T) = ⟨x, hxT⟩ := hr_retract ⟨x, hxT⟩
        rw [hrx] at hrx'
        exact congrArg Subtype.val hrx'.symm
      · rw [eq_top_iff]
        intro x _
        refine AddSubgroup.mem_sup.mpr ⟨(r x : G), (r x).2, x - (r x : G), ?_, add_sub_cancel _ _⟩
        change r (x - (r x : G)) = 0
        rw [map_sub, hr_retract, sub_self]
    have hRb : R ≠ ⊥ := by
      intro hbot
      apply hTt
      rw [← hTR.sup_eq_top, hbot, sup_bot_eq]
    have hRtf : IsAddTorsionFree R := by
      refine ⟨fun {n} hn a b _ hab ↦ ?_⟩
      have hsub : n • (a - b) = 0 := by rw [nsmul_sub, hab, sub_self]
      have hxT : ((a - b : R) : G) ∈ T :=
        isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero hn,
          congrArg Subtype.val hsub⟩
      have h0 : ((a - b : R) : G) = 0 :=
        AddSubgroup.mem_bot.mp (hTR.disjoint.le_bot ⟨hxT, (a - b).2⟩)
      exact sub_eq_zero.mp (Subtype.ext h0)
    have hTfi : IsFullyInvariant T := isFullyInvariant_torsion G
    obtain ⟨_, hRsis, fRT, hfRT⟩ :=
      (isISI_prod_iff_of_isFullyInvariant hTR hTb hRb hTfi).mp hISI
    have hpR : nsmulSubgroup R p ≠ ⊤ := by
      intro htop
      apply hfRT
      ext y
      have hy : y ∈ nsmulSubgroup R p := by rw [htop]; trivial
      rcases (mem_nsmulSubgroup_iff R p y).mp hy with ⟨z, hz⟩
      rw [← hz, map_nsmul, hpT (fRT z)]
      rfl
    exact ⟨p, T, R, hp, hTR, hTnt, hpT, hRsis, hRtf, hpR⟩
  · rintro ⟨p, T, R, hp, hTR, hTnt, hpT, hRsis, hRtf, hpR⟩
    have : Nontrivial T := hTnt
    have hTb : T ≠ ⊥ := ne_bot_of_nontrivial hTnt
    have hRb : R ≠ ⊥ := ne_bot_of_nontrivial hRsis.1
    have hT_eq_tor : T = AddCommGroup.torsion G := by
      refine le_antisymm ?_ ?_
      · intro x hxT
        refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p, hp.pos, ?_⟩
        exact congrArg Subtype.val (hpT ⟨x, hxT⟩)
      · intro x hxtor
        rcases AddSubgroup.mem_sup.mp (hTR.sup_eq_top ▸ trivial : x ∈ T ⊔ R) with
          ⟨t, htT, r, hrR, rfl⟩
        have ht_tor : t ∈ AddCommGroup.torsion G := by
          refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p, hp.pos, ?_⟩
          exact congrArg Subtype.val (hpT ⟨t, htT⟩)
        have hr_tor : r ∈ AddCommGroup.torsion G := by
          simpa using (AddCommGroup.torsion G).sub_mem hxtor ht_tor
        obtain ⟨m, hm_pos, hmr⟩ := hr_tor.exists_nsmul_eq_zero
        have hmR : m • (⟨r, hrR⟩ : R) = 0 := Subtype.ext hmr
        have hr0 : (⟨r, hrR⟩ : R) = 0 :=
          hRtf.eq_of_nsmul_eq_nsmul_of_addCommute hm_pos.ne' (AddCommute.all _ _)
            (hmR.trans (smul_zero m).symm)
        have hr0' : r = 0 := congrArg Subtype.val hr0
        simpa [hr0'] using htT
    have hTfi : IsFullyInvariant T := hT_eq_tor ▸ isFullyInvariant_torsion G
    have hTsis : IsSISimple T := isSISimple_of_prime_nsmul_eq_zero hp hpT
    have hfRT : ∃ f : R →+ T, f ≠ 0 := by
      have hq_nt : Nontrivial (R ⧸ nsmulSubgroup R p) := by
        obtain ⟨r₀, hr₀⟩ : ∃ r₀ : R, r₀ ∉ nsmulSubgroup R p := by
          by_contra hno; push Not at hno; exact hpR (eq_top_iff.mpr fun r _ ↦ hno r)
        refine ⟨⟨0, QuotientAddGroup.mk r₀, fun h0 ↦ hr₀ ?_⟩⟩
        exact (QuotientAddGroup.eq_zero_iff (N := nsmulSubgroup R p) (x := r₀)).mp h0.symm
      have hpQ : ∀ q : R ⧸ nsmulSubgroup R p, p • q = 0 := by
        intro q
        obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective q
        rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
        exact ⟨r, rfl⟩
      have : Fact p.Prime := ⟨hp⟩
      have : Module (ZMod p) (R ⧸ nsmulSubgroup R p) := AddCommGroup.zmodModule hpQ
      have : Module (ZMod p) T := AddCommGroup.zmodModule hpT
      obtain ⟨q₀, hq₀⟩ := exists_ne (0 : R ⧸ nsmulSubgroup R p)
      obtain ⟨t₀, ht₀⟩ := exists_ne (0 : T)
      have hli : LinearIndepOn (ZMod p) id ({q₀} : Set (R ⧸ nsmulSubgroup R p)) := by
        rw [linearIndepOn_iff]
        intro l hl hl0
        rw [Finsupp.mem_supported] at hl
        ext z
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        by_cases hzq : z = q₀
        · subst hzq
          by_contra hlz
          have hsum : (Finsupp.linearCombination (ZMod p) id) l = l z • z := by
            rw [Finsupp.linearCombination_apply, Finsupp.sum_eq_single z]
            · rfl
            · intro w _ hwz
              have hw0 : l w = 0 :=
                Classical.not_not.mp fun hnw ↦
                  hwz (Set.mem_singleton_iff.mp (hl (Finsupp.mem_support_iff.mpr hnw)))
              rw [hw0, zero_smul]
            · intro; simp
          rw [hsum] at hl0
          have h0 : z = 0 := by
            have := congrArg (fun w ↦ (l z)⁻¹ • w) hl0
            rw [smul_zero, smul_smul, inv_mul_cancel₀ hlz, one_smul] at this
            exact this
          exact hq₀ h0
        · exact Classical.not_not.mp fun hnz ↦
            hzq (Set.mem_singleton_iff.mp (hl (Finsupp.mem_support_iff.mpr hnz)))
      let b := Module.Basis.extend hli
      let φlin : (R ⧸ nsmulSubgroup R p) →ₗ[ZMod p] T := b.constr (ZMod p) (fun _ ↦ t₀)
      let f : R →+ T := φlin.toAddMonoidHom.comp (QuotientAddGroup.mk' (nsmulSubgroup R p))
      refine ⟨f, fun hf0 ↦ ?_⟩
      obtain ⟨r₀, hr₀⟩ := QuotientAddGroup.mk_surjective q₀
      have hval : f r₀ = t₀ := by
        change φlin.toFun (QuotientAddGroup.mk' (nsmulSubgroup R p) r₀) = t₀
        have hmk : QuotientAddGroup.mk' (nsmulSubgroup R p) r₀ = q₀ := hr₀
        rw [hmk]
        let qelt : hli.extend (Set.subset_univ ({q₀} : Set (R ⧸ nsmulSubgroup R p))) :=
          ⟨q₀, hli.subset_extend (Set.subset_univ _) (Set.mem_singleton q₀)⟩
        have hq_b : q₀ = b qelt := (Module.Basis.extend_apply_self hli qelt).symm
        rw [hq_b]
        exact Module.Basis.constr_basis b (ZMod p) (fun _ ↦ t₀) qelt
      have h0 : f r₀ = 0 := DFunLike.congr_fun hf0 r₀
      exact ht₀ (hval.symm.trans h0)
    exact (isISI_prod_iff_of_isFullyInvariant hTR hTb hRb hTfi).mpr ⟨hTsis, hRsis, hfRT⟩

/-- Proposition 2.20 (`main.tex:434-435`): A non-zero divisible group $D$ is an ISI-group if and
only if $D$ is torsion-free. -/
theorem isISI_iff_isAddTorsionFree_of_isDivisible {D : Type*} [AddCommGroup D] [Nontrivial D]
    [AddCommGroup.IsDivisible D] :
    IsISI D ↔ IsAddTorsionFree D := by
  constructor
  · intro hISI
    refine ⟨fun {n} hn a b _ hab ↦ ?_⟩
    by_contra hne
    let x := a - b
    have hx0 : x ≠ 0 := sub_ne_zero.mpr hne
    have hnx : n • x = 0 := by dsimp [x]; rw [nsmul_sub, hab, sub_self]
    have hx : IsOfFinAddOrder x :=
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero hn, hnx⟩
    have hord_pos : 0 < addOrderOf x := hx.addOrderOf_pos
    have hord_ne1 : addOrderOf x ≠ 1 := by
      intro h1
      have h1x : 1 • x = 0 := h1 ▸ addOrderOf_nsmul_eq_zero x
      exact hx0 (by simpa using h1x)
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hord_ne1
    rcases hpdvd with ⟨k, hk⟩
    have hk_pos : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hord_pos)
    have hkx0 : k • x ≠ 0 := fun h0 ↦
      Nat.not_lt_of_ge (addOrderOf_le_of_nsmul_eq_zero hk_pos h0)
        (by calc k = 1 * k := (one_mul k).symm
            _ < p * k := Nat.mul_lt_mul_of_pos_right hp.one_lt hk_pos
            _ = addOrderOf x := hk.symm)
    have hpkx : p • (k • x) = 0 := by
      rw [← mul_nsmul', ← hk, addOrderOf_nsmul_eq_zero]
    obtain ⟨y, hy⟩ := AddCommGroup.IsDivisible.exists_nsmul_eq (k • x) p hp.pos
    have hp2y : p ^ 2 • y = 0 := by
      rw [sq, mul_nsmul', hy, hpkx]
    have hsoc1_ne_bot : AddCommGroup.pSocle D p ≠ ⊥ := by
      intro hbot
      have hmem : k • x ∈ AddCommGroup.pSocle D p := hpkx
      rw [hbot, AddSubgroup.mem_bot] at hmem
      exact hkx0 hmem
    have hsoc1_lt_2 : AddCommGroup.pSocle D p < nsmulKerSubgroup D (p ^ 2) := by
      refine lt_of_le_of_ne ?_ ?_
      · intro z hz
        have hz' : p • z = 0 := hz
        rw [mem_nsmulKerSubgroup_iff, sq, mul_nsmul', hz', smul_zero]
      · intro heq
        have hy_mem : y ∈ nsmulKerSubgroup D (p ^ 2) := hp2y
        rw [← heq] at hy_mem
        have hpy0 : p • y = 0 := hy_mem
        exact hkx0 (hy.symm.trans hpy0)
    have hsoc1_ne_top : AddCommGroup.pSocle D p ≠ ⊤ := by
      intro htop
      have hy_mem : y ∈ AddCommGroup.pSocle D p := by rw [htop]; trivial
      exact hkx0 (hy.symm.trans hy_mem)
    have hsoc2_ne_top : nsmulKerSubgroup D (p ^ 2) ≠ ⊤ := by
      intro htop
      obtain ⟨d, hd0⟩ := exists_ne (0 : D)
      obtain ⟨z, hz⟩ := AddCommGroup.IsDivisible.exists_nsmul_eq d (p ^ 2)
        (pow_pos hp.pos 2)
      have hz_mem : z ∈ nsmulKerSubgroup D (p ^ 2) := by rw [htop]; trivial
      rw [mem_nsmulKerSubgroup_iff, hz] at hz_mem
      exact hd0 hz_mem
    have hsoc2_ne_bot : nsmulKerSubgroup D (p ^ 2) ≠ ⊥ :=
      fun hbot ↦ hsoc1_ne_bot (eq_bot_iff.mpr (hbot ▸ le_of_lt hsoc1_lt_2))
    have hsoc1_si : IsStronglyInvariant (AddCommGroup.pSocle D p) := by
      rw [isStronglyInvariant_iff]
      intro ψ ⟨z, hz⟩
      have hz' : p • (⟨z, hz⟩ : AddCommGroup.pSocle D p) = 0 := Subtype.ext hz
      change p • ψ ⟨z, hz⟩ = 0
      rw [← map_nsmul, hz', map_zero]
    have hsoc2_si : IsStronglyInvariant (nsmulKerSubgroup D (p ^ 2)) := by
      rw [isStronglyInvariant_iff]
      intro ψ ⟨z, hz⟩
      have hz' : p ^ 2 • (⟨z, hz⟩ : nsmulKerSubgroup D (p ^ 2)) = 0 := Subtype.ext hz
      change p ^ 2 • ψ ⟨z, hz⟩ = 0
      rw [← map_nsmul, hz', map_zero]
    have heq1 := hISI.2 (AddCommGroup.pSocle D p) (nsmulKerSubgroup D (p ^ 2))
      hsoc1_si hsoc1_ne_bot hsoc1_ne_top hsoc2_si hsoc2_ne_bot hsoc2_ne_top
    have heq2 := hISI.2 (nsmulKerSubgroup D (p ^ 2)) (AddCommGroup.pSocle D p)
      hsoc2_si hsoc2_ne_bot hsoc2_ne_top hsoc1_si hsoc1_ne_bot hsoc1_ne_top
    have heq_sub : AddCommGroup.pSocle D p = nsmulKerSubgroup D (p ^ 2) := le_antisymm
      (le_of_isStronglyInvariant_of_nonempty_addEquiv hsoc2_si heq2)
      (le_of_isStronglyInvariant_of_nonempty_addEquiv hsoc1_si heq1)
    exact (ne_of_lt hsoc1_lt_2) heq_sub
  · intro htf
    exact isSISimple_of_isDivisible_of_isAddTorsionFree.isISI

/-- Proposition 2.14 (`main.tex:377-378`): A non-reduced group $G$ is an ISI-group if and
only if $G = D \oplus R$ (`IsCompl D R`), where $D$ is a non-zero torsion-free divisible group
and $R$ is a torsion-free group with only trivial strongly invariant subgroups. -/
theorem isISI_iff_of_not_isReduced (hnotred : ¬ AddCommGroup.IsReduced G) :
    IsISI G ↔ ∃ (D R : AddSubgroup G), IsCompl D R ∧
      Nontrivial D ∧ AddCommGroup.IsDivisible D ∧ IsAddTorsionFree D ∧
      IsAddTorsionFree R ∧ ∀ S : AddSubgroup R, IsStronglyInvariant S → S = ⊥ ∨ S = ⊤ := by
  constructor
  · intro hISI
    let D := AddCommGroup.maxDivisibleSubgroup G
    have hDb : D ≠ ⊥ := by
      have hred := AddCommGroup.isReduced_iff_maxDivisibleSubgroup_eq_bot G
      exact fun hbot ↦ hnotred (hred.mpr hbot)
    have : Nontrivial D := nontrivial_of_ne_bot hDb
    have : AddCommGroup.IsDivisible D := AddCommGroup.instIsDivisibleMaxDivisibleSubgroup G
    let R := (AddSubgroup.divisibleRetraction D).ker
    have hDR : IsCompl D R := AddSubgroup.isCompl_ker_divisibleRetraction D
    have hDfi : IsFullyInvariant D := isFullyInvariant_maxDivisibleSubgroup G
    by_cases hRb : R = ⊥
    · have hDtop : D = ⊤ := by
        rw [← hDR.sup_eq_top, hRb, sup_bot_eq]
      let eD : G ≃+ D :=
        { toFun := fun x ↦ ⟨x, by rw [hDtop]; trivial⟩
          invFun := Subtype.val
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl }
      have hDISI : IsISI D := hISI.congr eD
      have hDtf : IsAddTorsionFree D := isISI_iff_isAddTorsionFree_of_isDivisible.mp hDISI
      have : Subsingleton R := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        have ha0 : a = 0 := by rw [← AddSubgroup.mem_bot, ← hRb]; exact ha
        have hb0 : b = 0 := by rw [← AddSubgroup.mem_bot, ← hRb]; exact hb
        exact Subtype.ext (ha0.trans hb0.symm)⟩
      have hRtf : IsAddTorsionFree R := inferInstance
      exact ⟨D, R, hDR, inferInstance, inferInstance, hDtf, hRtf,
        fun S _ ↦ Or.inl (Subsingleton.elim S ⊥)⟩
    · obtain ⟨hDsis, hRsis, fRD, hfRD⟩ :=
        (isISI_prod_iff_of_isFullyInvariant hDR hDb hRb hDfi).mp hISI
      have hDtf : IsAddTorsionFree D :=
        isISI_iff_isAddTorsionFree_of_isDivisible.mp hDsis.isISI
      have hRtf : IsAddTorsionFree R := by
        refine ⟨fun {n} hn a b _ hab ↦ ?_⟩
        by_contra hne
        let r := a - b
        have hr0 : r ≠ 0 := sub_ne_zero.mpr hne
        have hnr : n • r = 0 := by dsimp [r]; rw [nsmul_sub, hab, sub_self]
        let tR := AddCommGroup.torsion R
        have htRb : tR ≠ ⊥ := by
          intro hbot
          have hmem : r ∈ tR :=
            isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero hn, hnr⟩
          rw [hbot, AddSubgroup.mem_bot] at hmem
          exact hr0 hmem
        have htRsi : IsStronglyInvariant tR := by
          rw [isStronglyInvariant_iff]
          intro ψ ⟨x, hx⟩
          obtain ⟨m, hm, hmx⟩ := hx.exists_nsmul_eq_zero
          exact ψ.isOfFinAddOrder (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, Subtype.ext hmx⟩)
        have htRt : tR = ⊤ := (hRsis.2 tR htRsi).resolve_left htRb
        apply hfRD
        refine DFunLike.ext _ _ fun x ↦ ?_
        have hx_tor : x ∈ tR := by rw [htRt]; trivial
        obtain ⟨m, hm_pos, hmx⟩ := hx_tor.exists_nsmul_eq_zero
        have hmfx : m • fRD x = 0 := by rw [← map_nsmul, hmx, map_zero]
        exact hDtf.eq_of_nsmul_eq_nsmul_of_addCommute hm_pos.ne' (AddCommute.all _ _)
          (hmfx.trans (smul_zero m).symm)
      exact ⟨D, R, hDR, inferInstance, inferInstance, hDtf, hRtf, hRsis.2⟩
  · rintro ⟨D, R, hDR, hDnt, hDdiv, hDtf, hRtf, hRtriv⟩
    have : Nontrivial D := hDnt
    have : AddCommGroup.IsDivisible D := hDdiv
    have : IsAddTorsionFree D := hDtf
    have : IsAddTorsionFree R := hRtf
    have hDb : D ≠ ⊥ := ne_bot_of_nontrivial hDnt
    by_cases hRb : R = ⊥
    · have hDtop : D = ⊤ := by
        rw [← hDR.sup_eq_top, hRb, sup_bot_eq]
      let eD : D ≃+ G :=
        { toFun := Subtype.val
          invFun := fun x ↦ ⟨x, by rw [hDtop]; trivial⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl }
      have hDsis : IsSISimple D := isSISimple_of_isDivisible_of_isAddTorsionFree
      exact hDsis.isISI.congr eD
    · have : Nontrivial ↥R := nontrivial_of_ne_bot hRb
      have hRsis : IsSISimple ↥R := ⟨‹_›, hRtriv⟩
      have hDsis : IsSISimple ↥D := isSISimple_of_isDivisible_of_isAddTorsionFree
      by_cases hRdiv : AddCommGroup.IsDivisible ↥R
      · have : AddCommGroup.IsDivisible ↥R := hRdiv
        let e : D × R ≃+ G := addProdEquivOfIsCompl hDR
        have : Nontrivial (D × R) := inferInstance
        have hDR_sis : IsSISimple (D × R) := isSISimple_of_isDivisible_of_isAddTorsionFree
        exact hDR_sis.isISI.congr e
      · have hRred : AddCommGroup.IsReduced ↥R := by
          rw [AddCommGroup.isReduced_iff_maxDivisibleSubgroup_eq_bot]
          by_contra hdRb
          have hdRsi : IsStronglyInvariant (AddCommGroup.maxDivisibleSubgroup ↥R) := by
            rw [isStronglyInvariant_iff]
            intro ψ ⟨x, hx⟩
            have : AddCommGroup.IsDivisible (AddCommGroup.maxDivisibleSubgroup ↥R) :=
              AddCommGroup.instIsDivisibleMaxDivisibleSubgroup ↥R
            have : AddCommGroup.IsDivisible ψ.range :=
              AddCommGroup.IsDivisible.of_surjective ψ.rangeRestrict (fun ⟨_, z, rfl⟩ ↦ ⟨z, rfl⟩)
            exact AddCommGroup.le_maxDivisibleSubgroup (H := ψ.range) inferInstance ⟨⟨x, hx⟩, rfl⟩
          have hdRt : AddCommGroup.maxDivisibleSubgroup ↥R = ⊤ :=
            (hRsis.2 _ hdRsi).resolve_left hdRb
          apply hRdiv
          let eR : AddCommGroup.maxDivisibleSubgroup ↥R ≃+ ↥R :=
            { toFun := Subtype.val
              invFun := fun x ↦ ⟨x, by rw [hdRt]; trivial⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_add' := fun _ _ ↦ rfl }
          have : AddCommGroup.IsDivisible (AddCommGroup.maxDivisibleSubgroup ↥R) :=
            AddCommGroup.instIsDivisibleMaxDivisibleSubgroup ↥R
          exact AddCommGroup.IsDivisible.of_surjective eR.toAddMonoidHom eR.surjective
        have hD_eq_dG : D = AddCommGroup.maxDivisibleSubgroup G := by
          refine le_antisymm (AddCommGroup.le_maxDivisibleSubgroup D hDdiv) fun x hx ↦ ?_
          rcases AddSubgroup.mem_sup.mp (hDR.sup_eq_top ▸ trivial : x ∈ D ⊔ R) with
            ⟨d, hdD, r, hrR, rfl⟩
          have hr_div : r ∈ AddCommGroup.maxDivisibleSubgroup G := by
            have hd_div : d ∈ AddCommGroup.maxDivisibleSubgroup G :=
              AddCommGroup.le_maxDivisibleSubgroup D hDdiv hdD
            simpa using (AddCommGroup.maxDivisibleSubgroup G).sub_mem hx hd_div
          let e := addProdEquivOfIsCompl hDR
          let pR : G →+ ↥R := (AddMonoidHom.snd ↥D ↥R).comp e.symm.toAddMonoidHom
          have hpRr : pR r = ⟨r, hrR⟩ := by
            ext
            have he : e (0, ⟨r, hrR⟩) = r := by simp [e]
            have hsymm := congrArg e.symm he
            rw [AddEquiv.symm_apply_apply] at hsymm
            exact (congrArg (fun q : D × R ↦ (q.2 : G)) hsymm).symm
          have : AddCommGroup.IsDivisible (AddCommGroup.maxDivisibleSubgroup G) :=
            AddCommGroup.instIsDivisibleMaxDivisibleSubgroup G
          have : AddCommGroup.IsDivisible ((AddCommGroup.maxDivisibleSubgroup G).map pR) :=
            AddCommGroup.instIsDivisibleMap (AddCommGroup.maxDivisibleSubgroup G) pR
          have hr_in_dR : (⟨r, hrR⟩ : ↥R) ∈ AddCommGroup.maxDivisibleSubgroup ↥R :=
            AddCommGroup.le_maxDivisibleSubgroup
              (H := (AddCommGroup.maxDivisibleSubgroup G).map pR) inferInstance ⟨r, hr_div, hpRr⟩
          rw [(AddCommGroup.isReduced_iff_maxDivisibleSubgroup_eq_bot ↥R).mp hRred,
            AddSubgroup.mem_bot] at hr_in_dR
          have hr0 : r = 0 := congrArg Subtype.val hr_in_dR
          simpa [hr0] using hdD
        have hDfi : IsFullyInvariant D := hD_eq_dG ▸ isFullyInvariant_maxDivisibleSubgroup G
        have hfRD : ∃ f : ↥R →+ ↥D, f ≠ 0 := by
          let : Module ℚ ↥D := AddCommGroup.ratModuleOfIsDivisibleTorsionFree ↥D
          obtain ⟨r₀, hr₀⟩ := exists_ne (0 : ↥R)
          obtain ⟨d₀, hd₀⟩ := exists_ne (0 : ↥D)
          let embZ : ℤ →+ AddSubgroup.zmultiples r₀ :=
            { toFun := fun n ↦ ⟨n • r₀, ⟨n, rfl⟩⟩
              map_zero' := by ext; simp
              map_add' := fun a b ↦ by ext; simp [add_zsmul] }
          have hembZ_inj : Function.Injective embZ := by
            rw [injective_iff_map_eq_zero]
            intro n hn
            have hn0 : n • r₀ = 0 := congrArg Subtype.val hn
            cases n with
            | ofNat k =>
              have hk0 : k • r₀ = 0 := by simpa using hn0
              by_cases hkz : k = 0
              · simp [hkz]
              · exact absurd (hRtf.eq_of_nsmul_eq_nsmul_of_addCommute hkz (AddCommute.all _ _)
                  (hk0.trans (smul_zero k).symm)) hr₀
            | negSucc k =>
              have hk0 : (k + 1) • r₀ = 0 := by
                have : -((k + 1 : ℕ) • r₀) = 0 := by simpa [negSucc_zsmul] using hn0
                exact neg_eq_zero.mp this
              exact absurd (hRtf.eq_of_nsmul_eq_nsmul_of_addCommute (Nat.succ_ne_zero k)
                (AddCommute.all _ _) (hk0.trans (smul_zero (k + 1)).symm)) hr₀
          have hembZ_surj : Function.Surjective embZ := fun ⟨_, n, rfl⟩ ↦ ⟨n, rfl⟩
          let eZ := AddEquiv.ofBijective embZ ⟨hembZ_inj, hembZ_surj⟩
          let g₀ : AddSubgroup.zmultiples r₀ →+ ℚ :=
            (Int.castAddHom ℚ).comp eZ.symm.toAddMonoidHom
          obtain ⟨g, hg⟩ :=
            (AddCommGroup.IsDivisible.baer_int ℚ).extension_property_addMonoidHom
              (AddSubgroup.zmultiples r₀).subtype Subtype.val_injective g₀
          let sD : ℚ →+ ↥D :=
            { toFun := fun q ↦ q • d₀
              map_zero' := zero_smul ℚ d₀
              map_add' := fun a b ↦ add_smul a b d₀ }
          let f : ↥R →+ ↥D := sD.comp g
          refine ⟨f, fun hf0 ↦ ?_⟩
          have hr₀_mem : r₀ ∈ AddSubgroup.zmultiples r₀ := ⟨1, one_zsmul r₀⟩
          have heZ1 : eZ.symm ⟨r₀, hr₀_mem⟩ = 1 := by
            apply eZ.injective
            rw [AddEquiv.apply_symm_apply]
            apply Subtype.ext
            change (r₀ : ↥R) = (embZ 1 : ↥R)
            simp [embZ]
          have hgr₀ : g r₀ = 1 := by
            have hg1 := DFunLike.congr_fun hg ⟨r₀, hr₀_mem⟩
            dsimp [g₀] at hg1
            rw [heZ1] at hg1
            simpa using hg1
          have hval : f r₀ = d₀ := by
            change (g r₀) • d₀ = d₀
            rw [hgr₀, one_smul]
          have h0 : f r₀ = 0 := DFunLike.congr_fun hf0 r₀
          exact hd₀ (hval.symm.trans h0)
        exact (isISI_prod_iff_of_isFullyInvariant hDR hDb hRb hDfi).mpr ⟨hDsis, hRsis, hfRD⟩

end SplittingAndMixedAndNonReduced

end Papers.arxiv_2307_16224
