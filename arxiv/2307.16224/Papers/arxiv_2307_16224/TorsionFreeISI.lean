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

public import Papers.arxiv_2307_16224.SplittingISI

/-!
# Torsion-Free ISI-Groups, Direct Sums, Products, and Types

This module formalizes the torsion-free, direct-summand, direct-sum, direct-product, and type-set
results from Subsection 2.1 of Chekhlov and Danchev (`arXiv:2307.16224v1`, `main.tex:383-592`):

- $n$-divisibility on fully invariant subgroups (`nsmul_map_eq_of_isFullyInvariant`),
  prime-purity outside $\le 1$ prime (`isPrimePure_and_nsmulSubgroup_lt_of_isISI`), and
  socle/hull uniqueness (`aSocle_eq_of_isISI`, `homSubgroup_eq_of_isISI`).
- Summands, division closures (`IsISI.of_isCompl`, `IsStronglyInvariant.divisionSubgroup`,
  `IsStronglyIrreducible.of_isCompl`, `IsSISimple.of_isCompl`), and si-subgroups
  (`IsStronglyInvariant.isStronglyIrreducible_of_isISI`).
- Direct sums and powers (`divisionSubgroup_isStronglyInvariant_directSum`,
  `isStronglyIrreducible_directSum_iff`, `isSISimple_directSum_iff`, `IsISI.directSum`).
- Binary products (Proposition 2.26): sound sufficient and non-si-simple iff characterizations,
  plus counterexample (`exists_isISI_prod_violating_prop539`).
- Two-type theorem (`typeSet_eq_pair_of_isISI_of_not_isHomogeneous`), s-irreducibility of $G(t_2)$
  (`isStronglyIrreducible_typeSubgroup_of_isISI`), and homogeneity corollary
  (`isHomogeneous_and_nsmul_le_of_not_isPrimePure`).

## Source correspondence

- `main.tex` (`arXiv:2307.16224v1`), Subsection 2.1 (`main.tex:383-592`).

## Formalization Notes

- Proposition 2.26 (`main.tex:539-543`) claims that for ISI-groups $A, B$ with
  $\mathrm{Hom}(A, B) \ne 0$, $\mathrm{Hom}(B, A) \ne 0$, and nonzero si-subgroups $H \le A$,
  $F \le B$, $A \oplus B$ being an ISI-group implies $\mathrm{Hom}(H, B)H = F$ and
  $\mathrm{Hom}(F, A)F = H$. This fails when $A$ is si-simple and $B$ is not: $A = \mathbb{Z}$,
  $B = (\mathbb{Z}/2\mathbb{Z}) \times \mathbb{Z}$ yields $S_A(B) = B \ne F$ and
  $S_F(A) = 0 \ne A$ (`exists_isISI_prod_violating_prop539`).
-/

public section

namespace Papers.arxiv_2307_16224

open PaperLib
open scoped DirectSum

section Helpers

private lemma nontrivial_of_ne_bot {G : Type*} [AddCommGroup G] {H : AddSubgroup G}
    (h : H ≠ ⊥) : Nontrivial H := by
  obtain ⟨x, hxH, hx0⟩ : ∃ x ∈ H, x ≠ 0 := by
    by_contra hno; push Not at hno; exact h (eq_bot_iff.mpr fun x hx ↦ hno x hx)
  exact ⟨⟨0, ⟨x, hxH⟩, fun h0 ↦ hx0 (congrArg Subtype.val h0).symm⟩⟩

private lemma nontrivial_directSum {ι : Type*} [Nonempty ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] (hnt : ∀ i, Nontrivial (A i)) : Nontrivial (⨁ i, A i) := by
  classical
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have : Nontrivial (A i₀) := hnt i₀
  obtain ⟨a, ha0⟩ := exists_ne (0 : A i₀)
  refine ⟨⟨DirectSum.of A i₀ a, 0, fun h0 ↦ ha0 ?_⟩⟩
  have h1 := congrArg (fun x : ⨁ j, A j ↦ x i₀) h0
  simpa only [DirectSum.of_eq_same, DirectSum.zero_apply] using h1

private lemma nontrivial_prod_left {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Nontrivial A] : Nontrivial (A × B) := by
  obtain ⟨a, ha0⟩ := exists_ne (0 : A)
  exact ⟨⟨(a, 0), (0, 0), fun h0 ↦ ha0 (congrArg Prod.fst h0)⟩⟩

private lemma isAddTorsionFree_subtype {G : Type*} [AddCommGroup G] [hG : IsAddTorsionFree G]
    (H : AddSubgroup G) : IsAddTorsionFree H :=
  ⟨fun _ hn _ _ _ hab ↦ Subtype.ext
    (hG.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) (congrArg Subtype.val hab))⟩

private lemma isAddTorsionFree_directSum {ι : Type*} {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] (htf : ∀ i, IsAddTorsionFree (A i)) :
    IsAddTorsionFree (⨁ i, A i) := by
  refine ⟨fun _ hn _ _ _ hab ↦ ?_⟩; ext i
  have hi := congrArg (fun x : ⨁ j, A j ↦ x i) hab
  simp only [DirectSum.smul_apply] at hi
  exact (htf i).eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) hi

private lemma eq_of_nsmul_eq_nsmul {G : Type*} [AddCommGroup G] [hG : IsAddTorsionFree G]
    {n : ℕ} (hn : n ≠ 0) {a b : G} (h : n • a = n • b) : a = b :=
  hG.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all a b) h

private lemma map_subtype_eq_bot_iff {G : Type*} [AddCommGroup G] {H : AddSubgroup G}
    (S : AddSubgroup H) : S.map H.subtype = ⊥ ↔ S = ⊥ := by
  refine ⟨fun h ↦ eq_bot_iff.mpr fun x hx ↦ ?_, fun h ↦ h ▸ AddSubgroup.map_bot _⟩
  have hx' : (x : G) ∈ S.map H.subtype := AddSubgroup.mem_map_of_mem H.subtype hx
  rw [h, AddSubgroup.mem_bot] at hx'; exact Subtype.ext hx'

private lemma eq_of_isISI_of_proper {G : Type*} [AddCommGroup G] (hG : IsISI G)
    {H K : AddSubgroup G} (hH : IsStronglyInvariant H) (hHb : H ≠ ⊥) (hHt : H ≠ ⊤)
    (hK : IsStronglyInvariant K) (hKb : K ≠ ⊥) (hKt : K ≠ ⊤) : H = K :=
  le_antisymm
    (le_of_isStronglyInvariant_of_nonempty_addEquiv hK (hG.2 K H hK hKb hKt hH hHb hHt))
    (le_of_isStronglyInvariant_of_nonempty_addEquiv hH (hG.2 H K hH hHb hHt hK hKb hKt))

private lemma aSocle_ne_bot_of_exists_hom_ne_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (h : ∃ f : A →+ B, f ≠ 0) : aSocle A B ≠ ⊥ := by
  rcases h with ⟨f, hf⟩; intro hbot; apply hf; ext a
  have ha : f a ∈ aSocle A B := AddSubgroup.mem_iSup_of_mem f ⟨a, rfl⟩
  rw [hbot, AddSubgroup.mem_bot] at ha; exact ha

private noncomputable def subtypeMapEquiv {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    (S : AddSubgroup H) : S ≃+ S.map H.subtype where
  toFun s := ⟨(s.1 : G), AddSubgroup.mem_map_of_mem H.subtype s.2⟩
  invFun w := let h := AddSubgroup.mem_map.mp w.2; ⟨h.choose, h.choose_spec.1⟩
  left_inv s := Subtype.ext <| Subtype.ext
    (AddSubgroup.mem_map.mp (AddSubgroup.mem_map_of_mem H.subtype s.2)).choose_spec.2
  right_inv w := Subtype.ext (AddSubgroup.mem_map.mp w.2).choose_spec.2
  map_add' _ _ := Subtype.ext rfl

private lemma homSubgroup_map_le_of_le_self {G : Type*} [AddCommGroup G] {H : AddSubgroup G}
    {S : AddSubgroup H} (hS : IsStronglyInvariant S)
    (hsub : homSubgroup (S.map H.subtype) ≤ H) :
    homSubgroup (S.map H.subtype) ≤ S.map H.subtype := by
  let eS := subtypeMapEquiv H S
  refine iSup_le fun φ _ ⟨z, hz⟩ ↦ ?_; subst hz
  let φH : S →+ H :=
    { toFun := fun s ↦ ⟨φ (eS s), hsub (AddSubgroup.mem_iSup_of_mem φ ⟨eS s, rfl⟩)⟩
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun a b ↦ Subtype.ext (map_add φ (eS a) (eS b)) }
  have hz_eq : φ z = (φH (eS.symm z) : G) := by
    change φ z = φ (eS (eS.symm z)); rw [eS.apply_symm_apply]
  rw [hz_eq]
  exact AddSubgroup.mem_map_of_mem H.subtype ((isStronglyInvariant_iff S).mp hS φH _)

private lemma nsmulSubgroup_le_map_of_homSubgroup_eq_top {G : Type*} [AddCommGroup G]
    {p : ℕ} {H : AddSubgroup G} (hpG : nsmulSubgroup G p ≤ H) {S : AddSubgroup H}
    (hS : IsStronglyInvariant S) (htop : homSubgroup (S.map H.subtype) = ⊤) :
    nsmulSubgroup G p ≤ S.map H.subtype := by
  let eS := subtypeMapEquiv H S
  let SG := S.map H.subtype
  have hKM : homSubgroup SG ≤ SG.comap (nsmulAddMonoidHom p) := by
    refine iSup_le fun φ _ ⟨z, hz⟩ ↦ ?_; subst hz
    let φH : S →+ H :=
      { toFun := fun s ↦ ⟨p • φ (eS s), hpG ⟨φ (eS s), rfl⟩⟩
        map_zero' := Subtype.ext (by simp)
        map_add' := fun a b ↦ Subtype.ext (by simp [map_add, smul_add]) }
    have hmem : φH (eS.symm z) ∈ S := (isStronglyInvariant_iff S).mp hS φH (eS.symm z)
    have heq : p • φ z = (φH (eS.symm z) : G) := by
      change p • φ z = p • φ (eS (eS.symm z)); rw [eS.apply_symm_apply]
    change p • φ z ∈ SG; rw [heq]
    exact AddSubgroup.mem_map_of_mem H.subtype hmem
  rintro _ ⟨g, rfl⟩; exact hKM (by rw [htop]; trivial)

private lemma isPureSubgroup_map_of_isPureSubgroup {G : Type*} [AddCommGroup G]
    {H : AddSubgroup G} (hHp : IsPureSubgroup H) {S : AddSubgroup H} (hSp : IsPureSubgroup S) :
    IsPureSubgroup (S.map H.subtype) := by
  intro n hn g hng
  rcases AddSubgroup.mem_map.mp hng with ⟨x, hxS, hxg⟩
  rcases hHp n hn g (hxg ▸ x.2) with ⟨y, hyH, hny⟩
  have hnx : n • (⟨y, hyH⟩ : H) = x := Subtype.ext (hny.trans hxg.symm)
  rcases hSp n hn ⟨y, hyH⟩ (hnx ▸ hxS) with ⟨w, hwS, hnw⟩
  refine ⟨(w : G), AddSubgroup.mem_map_of_mem H.subtype hwS, ?_⟩
  calc n • (w : G) = ((n • w : H) : G) := rfl
    _ = ((n • (⟨y, hyH⟩ : H) : H) : G) := congrArg Subtype.val hnw
    _ = n • g := hny

private lemma baerType_subtype_eq_of_isPureSubgroup {G : Type*} [AddCommGroup G]
    {S : AddSubgroup G} (hSp : IsPureSubgroup S) (s : S) :
    baerType S s = baerType G (s : G) := by
  have hp_eq : ∀ p : Nat.Primes, pHeight S p.1 s = pHeight G p.1 (s : G) := fun p ↦ by
    refine le_antisymm (pHeight_le_map S.subtype p.1 s) (sSup_le_sSup fun n hn k hk ↦ ?_)
    rcases hn k hk with ⟨g, hg⟩
    rcases hSp (p.1 ^ k) (pow_pos p.2.pos k) g (hg ▸ s.2) with ⟨h, hh, hph⟩
    exact ⟨⟨h, hh⟩, Subtype.ext (hph.trans hg)⟩
  apply Quotient.sound; refine ⟨?_, fun p ↦ iff_of_eq (congrArg (· = ⊤) (hp_eq p))⟩
  have hemp :
      {p : Nat.Primes | characteristicSeq S s p ≠ characteristicSeq G (s : G) p} = ∅ := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact hp_eq p
  rw [hemp]; exact Set.finite_empty

private lemma isStronglyInvariant_prod_aSocle {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {H : AddSubgroup A} (hH : IsStronglyInvariant H) :
    IsStronglyInvariant (H.prod (aSocle H B)) := by
  let S : AddSubgroup B := aSocle H B; let U : AddSubgroup (A × B) := H.prod S
  rw [isStronglyInvariant_iff]; intro ψ ⟨x, hx⟩
  let inclH : H →+ U :=
    { toFun := fun a ↦ ⟨(a.1, 0), a.2, S.zero_mem⟩
      map_zero' := Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }
  let inclS : S →+ U :=
    { toFun := fun b ↦ ⟨(0, b.1), H.zero_mem, b.2⟩
      map_zero' := Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp) }
  have hx1 : ψ (inclH ⟨x.1, hx.1⟩) ∈ U :=
    ⟨(isStronglyInvariant_iff H).mp hH ((AddMonoidHom.fst A B).comp (ψ.comp inclH)) ⟨x.1, hx.1⟩,
      AddSubgroup.mem_iSup_of_mem ((AddMonoidHom.snd A B).comp (ψ.comp inclH))
        ⟨⟨x.1, hx.1⟩, rfl⟩⟩
  have hx2 : ψ (inclS ⟨x.2, hx.2⟩) ∈ U := by
    let KS : AddSubgroup B :=
      { carrier := {w : B | ∃ hw : w ∈ S, ψ (inclS ⟨w, hw⟩) ∈ U}
        zero_mem' := ⟨S.zero_mem, by
          change ψ (inclS 0) ∈ U; rw [map_zero, map_zero]; exact U.zero_mem⟩
        add_mem' := fun {u v} ⟨hu1, hu2⟩ ⟨hv1, hv2⟩ ↦ ⟨S.add_mem hu1 hv1, by
          change ψ (inclS (⟨u, hu1⟩ + ⟨v, hv1⟩)) ∈ U
          rw [map_add, map_add]; exact U.add_mem hu2 hv2⟩
        neg_mem' := fun {u} ⟨hu1, hu2⟩ ↦ ⟨S.neg_mem hu1, by
          change ψ (inclS (-⟨u, hu1⟩)) ∈ U; rw [map_neg, map_neg]; exact U.neg_mem hu2⟩ }
    have hSle : S ≤ KS := iSup_le fun f _ ⟨z, hz_eq⟩ ↦ by
      subst hz_eq
      have hfz : f z ∈ S := AddSubgroup.mem_iSup_of_mem f ⟨z, rfl⟩
      let fS : H →+ S := f.codRestrict S fun w ↦ AddSubgroup.mem_iSup_of_mem f ⟨w, rfl⟩
      refine ⟨hfz, ?_⟩; rw [show (⟨f z, hfz⟩ : S) = fS z from rfl]
      exact ⟨(isStronglyInvariant_iff H).mp hH
        ((AddMonoidHom.fst A B).comp (ψ.comp (inclS.comp fS))) z,
        AddSubgroup.mem_iSup_of_mem
          ((AddMonoidHom.snd A B).comp (ψ.comp (inclS.comp fS))) ⟨z, rfl⟩⟩
    exact (hSle hx.2).2
  rw [show (⟨x, hx⟩ : U) = inclH ⟨x.1, hx.1⟩ + inclS ⟨x.2, hx.2⟩ by ext <;> simp [inclH, inclS],
    map_add]
  exact U.add_mem hx1 hx2

end Helpers

section NsmulAndPrimePurity

/-- Observation (`main.tex:385`): If $G$ is torsion-free and $nG = G$ for $n \ne 0$, then $nH = H$
for every fully invariant subgroup $H \le G$. -/
theorem nsmul_map_eq_of_isFullyInvariant {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    {n : ℕ} (hn : n ≠ 0) (hdiv : nsmulSubgroup G n = ⊤) {H : AddSubgroup G}
    (hH : IsFullyInvariant H) :
    H.map (nsmulAddMonoidHom n) = H := by
  have hex : ∀ x : G, ∃ y : G, n • y = x := fun x ↦
    (mem_nsmulSubgroup_iff G n x).mp (hdiv ▸ trivial)
  choose inv hinv using hex
  let φ : G →+ G :=
    { toFun := inv
      map_zero' := eq_of_nsmul_eq_nsmul hn (by rw [hinv 0, smul_zero])
      map_add' := fun a b ↦ eq_of_nsmul_eq_nsmul hn
        (by rw [smul_add, hinv a, hinv b, hinv (a + b)]) }
  refine le_antisymm (fun _ ⟨x, hx, hx'⟩ ↦ hx' ▸ H.nsmul_mem hx n) fun x hx ↦ ?_
  exact ⟨inv x, (isFullyInvariant_iff H).mp hH φ hx, hinv x⟩

/-- Elementwise corollary of `nsmul_map_eq_of_isFullyInvariant`: under $nG = G$ ($n \ne 0$), every
element of a fully invariant subgroup $H \le G$ is divisible by $n$ inside $H$. -/
theorem exists_nsmul_eq_of_isFullyInvariant {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    {n : ℕ} (hn : n ≠ 0) (hdiv : nsmulSubgroup G n = ⊤) {H : AddSubgroup G}
    (hH : IsFullyInvariant H) :
    ∀ x ∈ H, ∃ y ∈ H, n • y = x := by
  intro x hx
  have hx' : x ∈ H.map (nsmulAddMonoidHom n) :=
    (nsmul_map_eq_of_isFullyInvariant hn hdiv hH).symm ▸ hx
  rcases AddSubgroup.mem_map.mp hx' with ⟨y, hy, rfl⟩
  exact ⟨y, hy, rfl⟩

/-- Helper for Proposition 2.17 (`main.tex:405-406`): in a torsion-free ISI-group $G$, if a proper
nonzero si-subgroup $H$ is not $p$-pure for a prime $p$, then $pG < H$. -/
theorem nsmulSubgroup_lt_of_not_isPrimePure {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (hG : IsISI G) {H : AddSubgroup G} (hH : IsStronglyInvariant H) (hHb : H ≠ ⊥) (hHt : H ≠ ⊤)
    {p : ℕ} (hp : p.Prime) (hnpp : ¬ IsPrimePure p H) :
    nsmulSubgroup G p < H := by
  have hnot_mem : ¬ ∀ g : G, p • g ∈ H → g ∈ H := by
    rwa [← isPrimePure_iff_of_isAddTorsionFree hp.ne_zero H]
  push Not at hnot_mem
  obtain ⟨g, hpgH, hg_notH⟩ := hnot_mem
  let K : AddSubgroup G := H ⊔ AddSubgroup.zmultiples g
  let F : AddSubgroup G := homSubgroup K
  have hFsi := isStronglyInvariant_homSubgroup K
  have hFb : F ≠ ⊥ := fun hbot ↦
    hHb (eq_bot_iff.mpr (hbot ▸ le_trans le_sup_left (le_homSubgroup K)))
  have hgF : g ∈ F := le_homSubgroup K (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples g))
  have hFt : F = ⊤ := by
    by_contra hFnt
    exact hg_notH ((eq_of_isISI_of_proper hG hFsi hFb hFnt hH hHb hHt) ▸ hgF)
  have hKM : K ≤ H.comap (nsmulAddMonoidHom p) := by
    refine sup_le (fun h hh ↦ H.nsmul_mem hh p) fun _ ⟨k, hk⟩ ↦ hk ▸ ?_
    change p • (k • g) ∈ H; rw [smul_comm p k g]; exact H.zsmul_mem hpgH k
  have hFM : F ≤ H.comap (nsmulAddMonoidHom p) := by
    refine iSup_le fun φ _ ⟨k, hk⟩ ↦ ?_; subst hk
    have hpkH : p • (k : G) ∈ H := hKM k.2
    let ψ : H →+ G := φ.comp (AddSubgroup.inclusion le_sup_left)
    have hmem : ψ ⟨p • (k : G), hpkH⟩ ∈ H :=
      (isStronglyInvariant_iff H).mp hH ψ ⟨p • (k : G), hpkH⟩
    have hinc : AddSubgroup.inclusion le_sup_left ⟨p • (k : G), hpkH⟩ = p • k := Subtype.ext rfl
    have heq : ψ ⟨p • (k : G), hpkH⟩ = p • φ k := by
      change φ (AddSubgroup.inclusion le_sup_left ⟨p • (k : G), hpkH⟩) = p • φ k
      rw [hinc, map_nsmul]
    change p • φ k ∈ H; exact heq ▸ hmem
  have hpG_le_H : nsmulSubgroup G p ≤ H := fun _ ⟨y, hy⟩ ↦ hy ▸ hFM (by rw [hFt]; trivial)
  refine lt_of_le_of_ne hpG_le_H fun heq ↦ ?_
  let f : G →+ H := (nsmulAddMonoidHom p : G →+ G).codRestrict H fun y ↦ heq ▸ ⟨y, rfl⟩
  have hfinj : Function.Injective f := fun _ _ hab ↦
    eq_of_nsmul_eq_nsmul hp.ne_zero (congrArg Subtype.val hab)
  have hfsurj : Function.Surjective f := fun ⟨x, hx⟩ ↦ by
    rcases (heq.symm ▸ hx : x ∈ nsmulSubgroup G p) with ⟨y, rfl⟩; exact ⟨y, rfl⟩
  exact hHt (eq_top_of_isStronglyInvariant_of_nonempty_addEquiv hH
    ⟨(AddEquiv.ofBijective f ⟨hfinj, hfsurj⟩).symm⟩)

/-- Uniqueness form of Proposition 2.17 (`main.tex:405-406`): for any proper nonzero strongly
invariant subgroup $H$ of a torsion-free ISI-group $G$, either $H$ is $q$-pure for all primes $q$,
or there exists a unique prime $p$ for which $H$ fails to be $p$-pure. -/
theorem exists_prime_unique_not_isPrimePure {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (hG : IsISI G) {H : AddSubgroup G} (hH : IsStronglyInvariant H) (hHb : H ≠ ⊥) (hHt : H ≠ ⊤) :
    (∀ q : ℕ, q.Prime → IsPrimePure q H) ∨ ∃! p : ℕ, p.Prime ∧ ¬ IsPrimePure p H := by
  by_cases hall : ∀ q : ℕ, q.Prime → IsPrimePure q H
  · exact Or.inl hall
  · push Not at hall; rcases hall with ⟨p, hp, hnp⟩
    refine Or.inr ⟨p, ⟨hp, hnp⟩, fun q ⟨hq, hnq⟩ ↦ ?_⟩; by_contra hne
    have hp_le := (nsmulSubgroup_lt_of_not_isPrimePure hG hH hHb hHt hp hnp).le
    have hq_le := (nsmulSubgroup_lt_of_not_isPrimePure hG hH hHb hHt hq hnq).le
    have hcop : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun hd ↦
      hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd).symm
    have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q := by
      have h0 := Nat.gcd_eq_gcd_ab p q; rw [hcop.gcd_eq_one] at h0; exact_mod_cast h0
    apply hHt; rw [eq_top_iff]; intro x _
    rw [← one_zsmul x, hbez, add_smul, mul_smul, mul_smul, smul_comm (p : ℤ), smul_comm (q : ℤ)]
    exact H.add_mem (H.zsmul_mem (by rw [natCast_zsmul]; exact hp_le ⟨x, rfl⟩) _)
      (H.zsmul_mem (by rw [natCast_zsmul]; exact hq_le ⟨x, rfl⟩) _)

/-- Proposition 2.17 (`main.tex:405-406`): If $G$ is a torsion-free ISI-group and $\{0\} \ne H < G$
is a si-subgroup, then $H$ is $q$-pure in $G$ for all primes $q$ except possibly one prime $p$, and
whenever $H$ is not $p$-pure for a prime $p$, one has $pG < H$. -/
theorem isPrimePure_and_nsmulSubgroup_lt_of_isISI {G : Type*} [AddCommGroup G]
    [IsAddTorsionFree G] (hG : IsISI G) {H : AddSubgroup G} (hH : IsStronglyInvariant H)
    (hHb : H ≠ ⊥) (hHt : H ≠ ⊤) :
    (∃ p : ℕ, ∀ q : ℕ, q.Prime → q ≠ p → IsPrimePure q H) ∧
      ∀ p : ℕ, p.Prime → ¬ IsPrimePure p H → nsmulSubgroup G p < H := by
  refine ⟨?_, fun p hp hnpp ↦ nsmulSubgroup_lt_of_not_isPrimePure hG hH hHb hHt hp hnpp⟩
  rcases exists_prime_unique_not_isPrimePure hG hH hHb hHt with hall | ⟨p, _, huniq⟩
  · exact ⟨0, fun q hq _ ↦ hall q hq⟩
  · exact ⟨p, fun q hq hqp ↦ by by_contra hnq; exact hqp (huniq q ⟨hq, hnq⟩)⟩

/-- Remark 2.18 (`main.tex:420`): In an ISI-group $G$ that is not si-simple with proper nonzero
si-subgroup $H$, every proper nonzero $A$-socle `aSocle A G` equals $H$. -/
theorem aSocle_eq_of_isISI {G A : Type*} [AddCommGroup G] [AddCommGroup A] (hG : IsISI G)
    (hnot : ¬ IsSISimple G) {H : AddSubgroup G} (hH : IsStronglyInvariant H) (hHb : H ≠ ⊥)
    (hHt : H ≠ ⊤) (hne1 : aSocle A G ≠ ⊥) (hne2 : aSocle A G ≠ ⊤) :
    aSocle A G = H := by
  have : Nontrivial G := hG.1
  obtain ⟨_, _, huniq⟩ := (isISI_iff_unique_proper_isStronglyInvariant hnot).mp hG
  exact (huniq (aSocle A G) ⟨isStronglyInvariant_aSocle A G, hne1, hne2⟩).trans
    (huniq H ⟨hH, hHb, hHt⟩).symm

/-- Variant of Remark 2.18 (`main.tex:420`) for `homSubgroup K`: every proper nonzero
`homSubgroup K` in an ISI-group $G$ equals any proper nonzero strongly invariant subgroup
$H \le G$. -/
theorem homSubgroup_eq_of_isISI {G : Type*} [AddCommGroup G] (hG : IsISI G)
    {H K : AddSubgroup G} (hH : IsStronglyInvariant H) (hHb : H ≠ ⊥) (hHt : H ≠ ⊤)
    (hne1 : homSubgroup K ≠ ⊥) (hne2 : homSubgroup K ≠ ⊤) :
    homSubgroup K = H :=
  eq_of_isISI_of_proper hG (isStronglyInvariant_homSubgroup K) hne1 hne2 hH hHb hHt

end NsmulAndPrimePurity

section SummandsAndSIrreducible

private lemma isStronglyInvariant_sup_aSocle {G : Type*} [AddCommGroup G] {A B : AddSubgroup G}
    (hAB : IsCompl A B) {H : AddSubgroup A} (hH : IsStronglyInvariant H) :
    IsStronglyInvariant (H.map A.subtype ⊔ (aSocle H B).map B.subtype) := by
  let e : A × B ≃+ G := addProdEquivOfIsCompl hAB
  have hmap : (H.prod (aSocle H B)).map e.toAddMonoidHom =
      H.map A.subtype ⊔ (aSocle H B).map B.subtype := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact AddSubgroup.add_mem_sup ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    · rintro _ ⟨a, ha, rfl⟩; exact ⟨(a, 0), ⟨ha, (aSocle H B).zero_mem⟩, add_zero (a : G)⟩
    · rintro _ ⟨b, hb, rfl⟩; exact ⟨(0, b), ⟨H.zero_mem, hb⟩, zero_add (b : G)⟩
  exact hmap ▸ (isStronglyInvariant_prod_aSocle hH).map_addEquiv e

private lemma comap_subtype_sup_map_eq {G : Type*} [AddCommGroup G] {A B : AddSubgroup G}
    (hAB : IsCompl A B) (H : AddSubgroup A) (K : AddSubgroup B) :
    (H.map A.subtype ⊔ K.map B.subtype).comap A.subtype = H := by
  ext a; refine ⟨fun ha ↦ ?_, fun ha ↦ AddSubgroup.mem_sup_left ⟨a, ha, rfl⟩⟩
  rcases AddSubgroup.mem_sup.mp ha with ⟨_, ⟨a', ha'H, rfl⟩, _, ⟨b', _, rfl⟩, hsum⟩
  have hdiff : (a : G) - (a' : G) = (b' : G) :=
    sub_eq_of_eq_add (by rw [add_comm]; exact hsum.symm)
  have h0 : (a : G) - (a' : G) = 0 :=
    AddSubgroup.mem_bot.mp (hAB.disjoint.le_bot ⟨A.sub_mem a.2 a'.2, hdiff ▸ b'.2⟩)
  exact (Subtype.ext (sub_eq_zero.mp h0)).symm ▸ ha'H

private lemma sup_map_ne_bot_left {G : Type*} [AddCommGroup G] {A B : AddSubgroup G}
    {H : AddSubgroup A} (hHb : H ≠ ⊥) (K : AddSubgroup B) :
    H.map A.subtype ⊔ K.map B.subtype ≠ ⊥ := fun hbot ↦ hHb (eq_bot_iff.mpr fun a ha ↦ by
  have haU : (a : G) ∈ H.map A.subtype ⊔ K.map B.subtype := AddSubgroup.mem_sup_left ⟨a, ha, rfl⟩
  rw [hbot, AddSubgroup.mem_bot] at haU; exact Subtype.ext haU)

private lemma sup_map_ne_top_left {G : Type*} [AddCommGroup G] {A B : AddSubgroup G}
    (hAB : IsCompl A B) {H : AddSubgroup A} (hHt : H ≠ ⊤) (K : AddSubgroup B) :
    H.map A.subtype ⊔ K.map B.subtype ≠ ⊤ := fun htop ↦ hHt (by
  rw [← comap_subtype_sup_map_eq hAB H K, htop]; rfl)

private lemma isPureSubgroup_sup_of_isCompl {G : Type*} [AddCommGroup G] {A B : AddSubgroup G}
    (hAB : IsCompl A B) {H : AddSubgroup A} {F : AddSubgroup B}
    (hHp : IsPureSubgroup H) (hFp : IsPureSubgroup F) :
    IsPureSubgroup (H.map A.subtype ⊔ F.map B.subtype) := by
  intro n hn g hng
  rcases AddSubgroup.mem_sup.mp (hAB.sup_eq_top ▸ trivial : g ∈ A ⊔ B) with
    ⟨a, ha, b, hb, rfl⟩
  rcases AddSubgroup.mem_sup.mp hng with ⟨_, ⟨h, hhH, rfl⟩, _, ⟨f, hfF, rfl⟩, hsum⟩
  have hnsum : n • a + n • b = (h : G) + (f : G) := by rw [← smul_add, ← hsum]; rfl
  have hdiff : n • a - (h : G) = (f : G) - n • b :=
    sub_eq_sub_iff_add_eq_add.mpr (by rw [hnsum, add_comm])
  have h0 : n • a - (h : G) = 0 := AddSubgroup.mem_bot.mp
    (hAB.disjoint.le_bot ⟨A.sub_mem (A.nsmul_mem ha n) h.2,
      hdiff ▸ B.sub_mem f.2 (B.nsmul_mem hb n)⟩)
  have ha_eq : n • a = (h : G) := sub_eq_zero.mp h0
  have hna : n • (⟨a, ha⟩ : A) = h := Subtype.ext ha_eq
  have hnb : n • (⟨b, hb⟩ : B) = f := Subtype.ext (add_left_cancel (calc
    (h : G) + n • b = n • a + n • b := by rw [ha_eq]
    _ = (h : G) + (f : G) := hnsum))
  rcases hHp n hn ⟨a, ha⟩ (hna ▸ hhH) with ⟨h', hh'H, hnh'⟩
  rcases hFp n hn ⟨b, hb⟩ (hnb ▸ hfF) with ⟨f', hf'F, hnf'⟩
  refine ⟨(h' : G) + (f' : G),
    AddSubgroup.add_mem_sup ⟨h', hh'H, rfl⟩ ⟨f', hf'F, rfl⟩, ?_⟩
  calc n • ((h' : G) + (f' : G)) = ((n • h' : A) : G) + ((n • f' : B) : G) := smul_add _ _ _
    _ = ((n • (⟨a, ha⟩ : A) : A) : G) + ((n • (⟨b, hb⟩ : B) : B) : G) := by rw [hnh', hnf']
    _ = n • (a + b) := (smul_add n a b).symm

/-- Lemma 2.19 (`main.tex:425`): A direct summand of an ISI-group $G$ is again an ISI-group. -/
theorem IsISI.of_isCompl {G : Type*} [AddCommGroup G] {A B : AddSubgroup G} (hAB : IsCompl A B)
    (hG : IsISI G) [Nontrivial A] :
    IsISI A := by
  refine ⟨inferInstance, fun S₁ S₂ hS₁ h1b h1t hS₂ h2b h2t ↦ ?_⟩
  have hUeq := eq_of_isISI_of_proper hG (isStronglyInvariant_sup_aSocle hAB hS₁)
    (sup_map_ne_bot_left h1b _) (sup_map_ne_top_left hAB h1t _)
    (isStronglyInvariant_sup_aSocle hAB hS₂)
    (sup_map_ne_bot_left h2b _) (sup_map_ne_top_left hAB h2t _)
  have hSeq : S₁ = S₂ := by
    rw [← comap_subtype_sup_map_eq hAB S₁ (aSocle S₁ B),
      ← comap_subtype_sup_map_eq hAB S₂ (aSocle S₂ B), hUeq]
  rw [hSeq]; exact ⟨AddEquiv.refl _⟩

/-- Lemma 2.23(1) (`main.tex:487-488`): If $H \le G$ is a strongly invariant subgroup of an additive
commutative group $G$ (in particular, torsion-free), then $H_* = H.\mathrm{divisionSubgroup}$ is
also strongly invariant in $G$. -/
theorem IsStronglyInvariant.divisionSubgroup {G : Type*} [AddCommGroup G]
    {H : AddSubgroup G} (hH : IsStronglyInvariant H) :
    IsStronglyInvariant (AddSubgroup.divisionSubgroup H) := by
  rw [isStronglyInvariant_iff]; intro ψ x
  rcases (AddSubgroup.mem_divisionSubgroup_iff).mp x.2 with ⟨n, hn, hnx⟩
  let hinc := AddSubgroup.le_divisionSubgroup H
  let ψ' : H →+ G := ψ.comp (AddSubgroup.inclusion hinc)
  have hmem : ψ' ⟨n • (x : G), hnx⟩ ∈ H := (isStronglyInvariant_iff H).mp hH ψ' ⟨n • (x : G), hnx⟩
  have hinc_eq : AddSubgroup.inclusion hinc ⟨n • (x : G), hnx⟩ = n • x := Subtype.ext rfl
  have heq : ψ' ⟨n • (x : G), hnx⟩ = n • ψ x := by
    change ψ (AddSubgroup.inclusion hinc ⟨n • (x : G), hnx⟩) = n • ψ x
    rw [hinc_eq, map_nsmul]
  exact (AddSubgroup.mem_divisionSubgroup_iff).mpr ⟨n, hn, heq ▸ hmem⟩

/-- Lemma 2.23(2) (`main.tex:490`, si-simple): A direct summand of a si-simple group $G$ is again
si-simple. -/
theorem IsSISimple.of_isCompl {G : Type*} [AddCommGroup G] {A B : AddSubgroup G}
    (hAB : IsCompl A B) (hG : IsSISimple G) [Nontrivial A] :
    IsSISimple A := by
  refine ⟨inferInstance, fun H hH ↦ ?_⟩
  by_cases hHb : H = ⊥
  · exact Or.inl hHb
  · right
    have hUt : H.map A.subtype ⊔ (aSocle H B).map B.subtype = ⊤ :=
      (hG.2 _ (isStronglyInvariant_sup_aSocle hAB hH)).resolve_left (sup_map_ne_bot_left hHb _)
    rw [← comap_subtype_sup_map_eq hAB H (aSocle H B), hUt]; rfl

/-- Lemma 2.23(2) (`main.tex:490`, s-irreducible): A direct summand of an s-irreducible group $G$ is
again s-irreducible. -/
theorem IsStronglyIrreducible.of_isCompl {G : Type*} [AddCommGroup G] {A B : AddSubgroup G}
    (hAB : IsCompl A B) (hG : IsStronglyIrreducible G) [Nontrivial A] :
    IsStronglyIrreducible A := by
  have : IsAddTorsionFree G := hG.2.1
  refine ⟨inferInstance, isAddTorsionFree_subtype A, fun H hHp hHsi ↦ ?_⟩
  by_cases hHb : H = ⊥
  · exact Or.inl hHb
  · right
    let F₀ : AddSubgroup B := aSocle H B
    let F : AddSubgroup B := AddSubgroup.divisionSubgroup F₀
    let U₀ : AddSubgroup G := H.map A.subtype ⊔ F₀.map B.subtype
    let U : AddSubgroup G := H.map A.subtype ⊔ F.map B.subtype
    have hFp : IsPureSubgroup F := by
      rw [isPureSubgroup_iff_divisionSubgroup_eq]; exact AddSubgroup.divisionSubgroup_idem F₀
    have hUp : IsPureSubgroup U := isPureSubgroup_sup_of_isCompl hAB hHp hFp
    have hU₀_le : U₀ ≤ U :=
      sup_le le_sup_left (le_trans (AddSubgroup.map_mono (AddSubgroup.le_divisionSubgroup F₀))
        le_sup_right)
    have hU_eq : U = AddSubgroup.divisionSubgroup U₀ := by
      refine le_antisymm ?_ ?_
      · intro x hx
        rcases AddSubgroup.mem_sup.mp hx with ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        rcases (AddSubgroup.mem_divisionSubgroup_iff).mp hb with ⟨n, hn, hnb⟩
        refine (AddSubgroup.mem_divisionSubgroup_iff).mpr ⟨n, hn, ?_⟩
        rw [smul_add]
        exact AddSubgroup.add_mem_sup ⟨n • a, H.nsmul_mem ha n, rfl⟩ ⟨n • b, hnb, rfl⟩
      · intro x hx
        rcases (AddSubgroup.mem_divisionSubgroup_iff).mp hx with ⟨n, hn, hnx⟩
        rcases hUp n hn x (hU₀_le hnx) with ⟨y, hyU, hny⟩
        exact eq_of_nsmul_eq_nsmul hn.ne' hny ▸ hyU
    have hUsi := hU_eq ▸ (isStronglyInvariant_sup_aSocle hAB hHsi).divisionSubgroup
    have hUt : U = ⊤ := (hG.2.2 U hUp hUsi).resolve_left
      fun hbot ↦ sup_map_ne_bot_left hHb F₀ (le_bot_iff.mp (hbot ▸ hU₀_le))
    rw [← comap_subtype_sup_map_eq hAB H F, show H.map A.subtype ⊔ F.map B.subtype = ⊤ from hUt]
    rfl

/-- Proposition 2.24 (`main.tex:503-504`): If $G$ is a torsion-free s-irreducible ISI-group with a
proper nonzero strongly invariant subgroup $H$ (which automatically forces `¬ IsSISimple G`), then
$H$ is also s-irreducible. -/
theorem IsStronglyInvariant.isStronglyIrreducible_of_isISI {G : Type*} [AddCommGroup G]
    (hirr : IsStronglyIrreducible G) (hISI : IsISI G)
    {H : AddSubgroup G} (hH : IsStronglyInvariant H) (hHb : H ≠ ⊥) (hHt : H ≠ ⊤) :
    IsStronglyIrreducible H := by
  have : IsAddTorsionFree G := hirr.2.1
  have : Nontrivial H := nontrivial_of_ne_bot hHb
  have hnotpure : ¬ ∀ p : ℕ, p.Prime → IsPrimePure p H := fun hall ↦ by
    rcases hirr.2.2 H (isPureSubgroup_of_forall_isPrimePure hall) hH with rfl | rfl
    · exact hHb rfl
    · exact hHt rfl
  push Not at hnotpure; obtain ⟨p, hp, hnpp⟩ := hnotpure
  have hpG_lt_H := nsmulSubgroup_lt_of_not_isPrimePure hISI hH hHb hHt hp hnpp
  refine ⟨inferInstance, isAddTorsionFree_subtype H, fun S hSp hSsi ↦ ?_⟩
  by_cases hSb : S = ⊥
  · exact Or.inl hSb
  · right
    let SG : AddSubgroup G := S.map H.subtype
    let F : AddSubgroup G := homSubgroup SG
    have hFb : F ≠ ⊥ := homSubgroup_ne_bot (mt (map_subtype_eq_bot_iff S).mp hSb)
    rw [eq_top_iff]; intro x _
    by_cases hFt : F = ⊤
    · have hpG_le_SG := nsmulSubgroup_le_map_of_homSubgroup_eq_top hpG_lt_H.le hSsi hFt
      rcases AddSubgroup.mem_map.mp (hpG_le_SG ⟨(x : G), rfl⟩) with ⟨y, hyS, hpy⟩
      rcases hSp p hp.pos x ((Subtype.ext hpy.symm : p • x = y) ▸ hyS) with ⟨w, hwS, hpw⟩
      exact (eq_of_nsmul_eq_nsmul hp.ne_zero hpw) ▸ hwS
    · have hFH : F = H :=
        eq_of_isISI_of_proper hISI (isStronglyInvariant_homSubgroup SG) hFb hFt hH hHb hHt
      have hxF : (x : G) ∈ F := hFH.symm ▸ x.2
      have hxSG : (x : G) ∈ SG := homSubgroup_map_le_of_le_self hSsi hFH.le hxF
      rcases AddSubgroup.mem_map.mp hxSG with ⟨y, hyS, hyx⟩
      exact Subtype.ext hyx ▸ hyS

end SummandsAndSIrreducible

section DirectSums

private lemma mem_iSup_range_directSum_iff {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] (S : Set ι) (x : ⨁ i, A i) :
    x ∈ (⨆ j ∈ S, (DirectSum.of A j).range) ↔ ∀ i, x i ≠ 0 → i ∈ S := by
  classical
  constructor
  · intro hx
    let P : AddSubgroup (⨁ i, A i) :=
      { carrier := {y | ∀ i, y i ≠ 0 → i ∈ S}
        zero_mem' := fun _ h ↦ absurd rfl h
        add_mem' := fun {u v} hu hv i hne ↦ by
          by_cases hu0 : u i = 0
          · exact hv i fun hv0 ↦ hne (by simp only [DirectSum.add_apply, hu0, hv0, add_zero])
          · exact hu i hu0
        neg_mem' := fun {u} hu i hne ↦ hu i fun h0 ↦ hne (by
          change -(u i) = 0; rw [h0, neg_zero]) }
    have hle : (⨆ j ∈ S, (DirectSum.of A j).range) ≤ P := by
      refine iSup₂_le fun j hj ↦ ?_
      rintro _ ⟨a, rfl⟩ i hne
      by_cases hij : j = i
      · exact hij ▸ hj
      · exact absurd (DirectSum.of_eq_of_ne j i a (Ne.symm hij)) hne
    exact hle hx
  · intro hx; rw [← DFinsupp.sum_single (f := x)]
    exact sum_mem fun i hi ↦ AddSubgroup.mem_iSup_of_mem i
      (AddSubgroup.mem_iSup_of_mem (hx i (DFinsupp.mem_support_iff.mp hi)) ⟨x i, rfl⟩)

private lemma isCompl_iSup_directSum {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] (J : Set ι) :
    IsCompl (⨆ j ∈ J, (DirectSum.of A j).range) (⨆ j ∈ Jᶜ, (DirectSum.of A j).range) := by
  classical
  rw [isCompl_iff]
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxJ, hxJc⟩ ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · rw [AddSubgroup.mem_bot]; ext i; by_contra hne
    exact (mem_iSup_range_directSum_iff Jᶜ x).mp hxJc i hne
      ((mem_iSup_range_directSum_iff J x).mp hxJ i hne)
  · refine AddSubgroup.mem_sup.mpr
      ⟨∑ i ∈ x.support with i ∈ J, DirectSum.of A i (x i),
        sum_mem fun i hi ↦ AddSubgroup.mem_iSup_of_mem i
          (AddSubgroup.mem_iSup_of_mem (Finset.mem_filter.mp hi).2 ⟨x i, rfl⟩),
        ∑ i ∈ x.support with i ∉ J, DirectSum.of A i (x i),
        sum_mem fun i hi ↦ AddSubgroup.mem_iSup_of_mem i
          (AddSubgroup.mem_iSup_of_mem (Finset.mem_filter.mp hi).2 ⟨x i, rfl⟩),
        ?_⟩
    rw [Finset.sum_filter_add_sum_filter_not]; exact DFinsupp.sum_single (f := x)

private lemma isStronglyInvariant_comap_directSum {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] {H : AddSubgroup (⨁ i, A i)} (hH : IsStronglyInvariant H)
    (i : ι) :
    IsStronglyInvariant (H.comap (DirectSum.of A i)) := by
  rw [isStronglyInvariant_iff]; intro ψ ⟨a, ha⟩
  let π : (⨁ j, A j) →+ (⨁ j, A j) :=
    (DirectSum.of A i).comp (DirectSum.component ℤ ι A i).toAddMonoidHom
  let compH : H →+ H.comap (DirectSum.of A i) :=
    { toFun := fun x ↦ ⟨x.1 i, by
        change DirectSum.of A i (x.1 i) ∈ H
        rw [show DirectSum.of A i (x.1 i) = π x.1 from rfl]
        exact (isFullyInvariant_iff H).mp hH.isFullyInvariant π x.2⟩
      map_zero' := Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }
  have hmem := (isStronglyInvariant_iff H).mp hH
    ((DirectSum.of A i).comp (ψ.comp compH)) ⟨DirectSum.of A i a, ha⟩
  have hval : compH ⟨DirectSum.of A i a, ha⟩ = ⟨a, ha⟩ := Subtype.ext (DirectSum.of_eq_same i a)
  change DirectSum.of A i (ψ ⟨a, ha⟩) ∈ H; rw [← hval]; exact hmem

private lemma directSum_mem_of_hom {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] {H : AddSubgroup (⨁ i, A i)} (hH : IsStronglyInvariant H)
    {i k : ι} (f : A i →+ A k) {a : A i} (haH : DirectSum.of A i a ∈ H) :
    DirectSum.of A k (f a) ∈ H := by
  let ψ : H →+ ⨁ s, A s := (DirectSum.of A k).comp
    (f.comp ((DirectSum.component ℤ ι A i).toAddMonoidHom.comp H.subtype))
  have hmem := (isStronglyInvariant_iff H).mp hH ψ ⟨DirectSum.of A i a, haH⟩
  have hval : ψ ⟨DirectSum.of A i a, haH⟩ = DirectSum.of A k (f a) :=
    congrArg (DirectSum.of A k ∘ f) (DirectSum.component.lof_self ℤ i a)
  exact hval ▸ hmem

private lemma isStronglyInvariant_iSup_hom_set {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] (i : ι)
    (hvanish : ∀ s t : ι, (∃ f : A i →+ A s, f ≠ 0) →
      (∀ f : A i →+ A t, f = 0) → ∀ α : A s →+ A t, (∀ f : A i →+ A s, α.comp f = 0) → α = 0) :
    IsStronglyInvariant (⨆ s ∈ {s : ι | ∃ f : A i →+ A s, f ≠ 0}, (DirectSum.of A s).range) := by
  let S : Set ι := {s : ι | ∃ f : A i →+ A s, f ≠ 0}
  let H : AddSubgroup (⨁ s, A s) := ⨆ s ∈ S, (DirectSum.of A s).range
  rw [isStronglyInvariant_iff]; intro ψ ⟨x, hx⟩; rw [mem_iSup_range_directSum_iff]
  intro t hne; by_contra htS
  have ht_zero : ∀ f : A i →+ A t, f = 0 := fun f ↦ by by_contra hf; exact htS ⟨f, hf⟩
  let K : AddSubgroup (⨁ s, A s) :=
    { carrier := {y | ∃ hy : y ∈ H, (ψ ⟨y, hy⟩) t = 0}
      zero_mem' := ⟨H.zero_mem, by change (ψ 0) t = 0; rw [map_zero, DirectSum.zero_apply]⟩
      add_mem' := fun {u v} ⟨hu1, hu2⟩ ⟨hv1, hv2⟩ ↦ ⟨H.add_mem hu1 hv1, by
        change (ψ (⟨u, hu1⟩ + ⟨v, hv1⟩)) t = 0
        rw [map_add, DirectSum.add_apply, hu2, hv2, add_zero]⟩
      neg_mem' := fun {u} ⟨hu1, hu2⟩ ↦ ⟨H.neg_mem hu1, by
        change (ψ (-⟨u, hu1⟩)) t = 0; rw [map_neg]
        change -(ψ ⟨u, hu1⟩) t = 0; rw [hu2, neg_zero]⟩ }
  have hHK : H ≤ K := iSup₂_le fun s hsS _ ⟨a, ha⟩ ↦ ha ▸ by
    have hms : ∀ b : A s, DirectSum.of A s b ∈ H := fun b ↦
      AddSubgroup.mem_iSup_of_mem s (AddSubgroup.mem_iSup_of_mem hsS ⟨b, rfl⟩)
    let α : A s →+ A t :=
      { toFun := fun b ↦ (ψ ⟨DirectSum.of A s b, hms b⟩) t
        map_zero' := by
          rw [show (⟨DirectSum.of A s 0, hms 0⟩ : H) = 0 by ext; simp,
            map_zero, DirectSum.zero_apply]
        map_add' := fun b₁ b₂ ↦ by
          rw [show (⟨DirectSum.of A s (b₁ + b₂), hms (b₁ + b₂)⟩ : H) =
            ⟨DirectSum.of A s b₁, hms b₁⟩ + ⟨DirectSum.of A s b₂, hms b₂⟩ by ext; simp [map_add],
            map_add, DirectSum.add_apply] }
    exact ⟨hms a, DFunLike.congr_fun (hvanish s t hsS ht_zero α fun f ↦ ht_zero (α.comp f)) a⟩
  exact hne (hHK hx).2

private lemma iSup_hom_set_ne_bot_ne_top {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] {i j : ι} (hnti : Nontrivial (A i)) (hntj : Nontrivial (A j))
    (hno : ∀ f : A i →+ A j, f = 0) :
    let S : Set ι := {s : ι | ∃ f : A i →+ A s, f ≠ 0}
    let H : AddSubgroup (⨁ s, A s) := ⨆ s ∈ S, (DirectSum.of A s).range
    H ≠ ⊥ ∧ H ≠ ⊤ := by
  intro S H
  have hiS : i ∈ S := ⟨AddMonoidHom.id (A i), fun h0 ↦ by
    obtain ⟨a, ha0⟩ := @exists_ne (A i) hnti 0; exact ha0 (DFunLike.congr_fun h0 a)⟩
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · obtain ⟨a, ha0⟩ := @exists_ne (A i) hnti 0
    have hmem : DirectSum.of A i a ∈ H :=
      AddSubgroup.mem_iSup_of_mem i (AddSubgroup.mem_iSup_of_mem hiS ⟨a, rfl⟩)
    rw [hbot, AddSubgroup.mem_bot] at hmem
    have h0 := congrArg (fun x : ⨁ s, A s ↦ x i) hmem
    simp only [DirectSum.of_eq_same, DirectSum.zero_apply] at h0; exact ha0 h0
  · obtain ⟨b, hb0⟩ := @exists_ne (A j) hntj 0
    have hmem : DirectSum.of A j b ∈ H := by rw [htop]; trivial
    rw [mem_iSup_range_directSum_iff] at hmem
    exact (fun ⟨f, hf⟩ ↦ hf (hno f)) (hmem j (by simpa only [DirectSum.of_eq_same] using hb0))

/-- Proposition 2.25(1) (`main.tex:516-518`): For any strongly invariant subgroup $H$ of a direct
sum $G = \bigoplus_{i \in \iota} A_i$ of s-irreducible torsion-free groups, its division closure
$H_* = H.\mathrm{divisionSubgroup}$ is a fully invariant direct summand $\bigoplus_{j \in J} A_j$
of $G$. -/
theorem divisionSubgroup_isStronglyInvariant_directSum {ι : Type*} [DecidableEq ι]
    {A : ι → Type*} [∀ i, AddCommGroup (A i)] (hirr : ∀ i, IsStronglyIrreducible (A i))
    {H : AddSubgroup (⨁ i, A i)} (hH : IsStronglyInvariant H) :
    ∃ J : Set ι, AddSubgroup.divisionSubgroup H = ⨆ j ∈ J, (DirectSum.of A j).range ∧
      IsFullyInvariant (AddSubgroup.divisionSubgroup H) ∧
      ∃ K : AddSubgroup (⨁ i, A i), IsCompl (AddSubgroup.divisionSubgroup H) K := by
  have hGtf : IsAddTorsionFree (⨁ i, A i) := isAddTorsionFree_directSum fun i ↦ (hirr i).2.1
  have hdiv_si := hH.divisionSubgroup
  have hdiv_fi := hdiv_si.isFullyInvariant
  let J : Set ι := {j : ι | (AddSubgroup.divisionSubgroup H).comap (DirectSum.of A j) ≠ ⊥}
  have hcomp_eq : ∀ j : ι,
      ((AddSubgroup.divisionSubgroup H).comap (DirectSum.of A j) = ⊥) ∨
        ((AddSubgroup.divisionSubgroup H).comap (DirectSum.of A j) = ⊤) := fun j ↦ by
    have hjpure : IsPureSubgroup ((AddSubgroup.divisionSubgroup H).comap (DirectSum.of A j)) := by
      intro n hn a hna; refine ⟨a, ?_, rfl⟩
      have ha_div :
          DirectSum.of A j a ∈ AddSubgroup.divisionSubgroup (AddSubgroup.divisionSubgroup H) :=
        (AddSubgroup.mem_divisionSubgroup_iff).mpr
          ⟨n, hn, (map_nsmul (DirectSum.of A j) n a).symm ▸ hna⟩
      rwa [AddSubgroup.divisionSubgroup_idem] at ha_div
    exact (hirr j).2.2 _ hjpure (isStronglyInvariant_comap_directSum hdiv_si j)
  have hEq : AddSubgroup.divisionSubgroup H = ⨆ j ∈ J, (DirectSum.of A j).range := by
    refine le_antisymm ?_ ?_
    · rw [eq_iSup_inf_of_of_isFullyInvariant hdiv_fi]
      refine iSup_le fun j ↦ ?_
      rcases hcomp_eq j with hbot | htop
      · rintro _ ⟨hx, a, rfl⟩; rw [show a = 0 from hbot.le hx, map_zero]; exact zero_mem _
      · have hj : j ∈ J := fun hb ↦ by
          have : Nontrivial (A j) := (hirr j).1; exact top_ne_bot (htop.symm.trans hb)
        exact le_trans inf_le_right
          (le_iSup₂ (f := fun i (_ : i ∈ J) ↦ (DirectSum.of A i).range) j hj)
    · refine iSup₂_le fun j hj ↦ ?_; rintro _ ⟨a, rfl⟩
      have htop := (hcomp_eq j).resolve_left hj
      exact (by rw [htop]; trivial :
        a ∈ (AddSubgroup.divisionSubgroup H).comap (DirectSum.of A j))
  exact ⟨J, hEq, hdiv_fi, ⨆ j ∈ Jᶜ, (DirectSum.of A j).range,
    hEq.symm ▸ isCompl_iSup_directSum J⟩

/-- Pure specialization of Proposition 2.25(1) (`main.tex:516-518`): every pure strongly invariant
subgroup $H$ of a direct sum of s-irreducible torsion-free groups coincides with a fully invariant
summand. -/
theorem pure_isStronglyInvariant_directSum {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] (hirr : ∀ i, IsStronglyIrreducible (A i))
    {H : AddSubgroup (⨁ i, A i)} (hHp : IsPureSubgroup H) (hH : IsStronglyInvariant H) :
    ∃ J : Set ι, H = ⨆ j ∈ J, (DirectSum.of A j).range ∧ IsFullyInvariant H ∧
      ∃ K : AddSubgroup (⨁ i, A i), IsCompl H K := by
  have hGtf : IsAddTorsionFree (⨁ i, A i) := isAddTorsionFree_directSum fun i ↦ (hirr i).2.1
  have hdiv : AddSubgroup.divisionSubgroup H = H :=
    (isPureSubgroup_iff_divisionSubgroup_eq H).mp hHp
  simpa only [hdiv] using divisionSubgroup_isStronglyInvariant_directSum hirr hH

/-- Proposition 2.25(2) (`main.tex:519-520`): A direct sum $\bigoplus_{i \in \iota} A_i$
($|\iota| \ge 2$) of s-irreducible torsion-free groups is s-irreducible if and only if
$\mathrm{Hom}(A_i, A_j) \ne 0$ for all $i, j \in \iota$. -/
theorem isStronglyIrreducible_directSum_iff {ι : Type*} [Nontrivial ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] (hirr : ∀ i, IsStronglyIrreducible (A i)) :
    IsStronglyIrreducible (⨁ i, A i) ↔ ∀ i j : ι, ∃ f : A i →+ A j, f ≠ 0 := by
  classical
  have hGtf : IsAddTorsionFree (⨁ i, A i) := isAddTorsionFree_directSum fun i ↦ (hirr i).2.1
  have hGnt : Nontrivial (⨁ i, A i) := nontrivial_directSum fun i ↦ (hirr i).1
  constructor
  · intro hGirr i j; by_contra hno; push Not at hno
    let S : Set ι := {s : ι | ∃ f : A i →+ A s, f ≠ 0}
    let H : AddSubgroup (⨁ s, A s) := ⨆ s ∈ S, (DirectSum.of A s).range
    obtain ⟨hHb, hHt⟩ := iSup_hom_set_ne_bot_ne_top (hirr i).1 (hirr j).1 hno
    have hHp : IsPureSubgroup H := fun n hn x hnx ↦ ⟨x, by
      rw [mem_iSup_range_directSum_iff] at hnx ⊢
      intro s hxs; apply hnx s; intro h0; apply hxs
      have h0' : n • x s = 0 := by simpa only [DirectSum.smul_apply] using h0
      have : IsAddTorsionFree (A s) := (hirr s).2.1
      exact eq_of_nsmul_eq_nsmul hn.ne' (h0'.trans (smul_zero n).symm), rfl⟩
    have hHsi : IsStronglyInvariant H :=
      isStronglyInvariant_iSup_hom_set i fun s t hsS _ α hcomp ↦ by
        let soc : AddSubgroup (A s) := aSocle (A i) (A s)
        have : IsAddTorsionFree (A s) := (hirr s).2.1
        have hdiv_si := (isStronglyInvariant_aSocle (A i) (A s)).divisionSubgroup
        have hdiv_p : IsPureSubgroup (AddSubgroup.divisionSubgroup soc) :=
          (isPureSubgroup_iff_divisionSubgroup_eq _).mpr (AddSubgroup.divisionSubgroup_idem soc)
        have hdiv_b : AddSubgroup.divisionSubgroup soc ≠ ⊥ := fun hbot ↦
          aSocle_ne_bot_of_exists_hom_ne_zero hsS
            (eq_bot_iff.mpr (hbot ▸ AddSubgroup.le_divisionSubgroup soc))
        have hdiv_top :=
          ((hirr s).2.2 (AddSubgroup.divisionSubgroup soc) hdiv_p hdiv_si).resolve_left hdiv_b
        have hsoc_le_ker : soc ≤ α.ker := by
          refine iSup_le fun f _ ⟨z, hz_eq⟩ ↦ ?_; subst hz_eq
          exact DFunLike.congr_fun (hcomp f) z
        ext a
        have ha_div : a ∈ AddSubgroup.divisionSubgroup soc := by rw [hdiv_top]; trivial
        rcases (AddSubgroup.mem_divisionSubgroup_iff).mp ha_div with ⟨n, hn, hna⟩
        have hnα : n • α a = 0 := by rw [← map_nsmul]; exact hsoc_le_ker hna
        have : IsAddTorsionFree (A t) := (hirr t).2.1
        exact eq_of_nsmul_eq_nsmul hn.ne' (hnα.trans (smul_zero n).symm)
    rcases hGirr.2.2 H hHp hHsi with h | h <;> [exact hHb h; exact hHt h]
  · intro hhom
    refine ⟨hGnt, hGtf, fun H hHp hHsi ↦ ?_⟩
    by_cases hHb : H = ⊥
    · exact Or.inl hHb
    · right
      obtain ⟨J, hHJ, _, _⟩ := pure_isStronglyInvariant_directSum hirr hHp hHsi
      obtain ⟨i, hiJ⟩ : J.Nonempty := by_contra fun hno ↦ hHb <| by
        rw [hHJ, Set.not_nonempty_iff_eq_empty.mp hno]; simp
      have hJuniv : J = Set.univ := by
        ext k; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        obtain ⟨f, hf⟩ := hhom i k
        obtain ⟨a, ha⟩ : ∃ a : A i, f a ≠ 0 := by
          by_contra hno; push Not at hno; exact hf (DFunLike.ext _ _ hno)
        have haH : DirectSum.of A i a ∈ H := by
          rw [hHJ]; exact AddSubgroup.mem_iSup_of_mem i (AddSubgroup.mem_iSup_of_mem hiJ ⟨a, rfl⟩)
        have hmem := directSum_mem_of_hom hHsi f haH
        rw [hHJ, mem_iSup_range_directSum_iff] at hmem
        exact hmem k (by simpa only [DirectSum.of_eq_same] using ha)
      rw [hHJ, hJuniv, eq_top_iff]
      intro x _; rw [mem_iSup_range_directSum_iff]; exact fun _ _ ↦ trivial

/-- Proposition 2.25(3) (`main.tex:521-522`): A direct sum $\bigoplus_{i \in \iota} A_i$
($|\iota| \ge 2$) of si-simple groups is si-simple iff $\mathrm{Hom}(A_i, A_j) \ne 0$ for all
$i, j \in \iota$. -/
theorem isSISimple_directSum_iff {ι : Type*} [Nontrivial ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] (hsis : ∀ i, IsSISimple (A i)) :
    IsSISimple (⨁ i, A i) ↔ ∀ i j : ι, ∃ f : A i →+ A j, f ≠ 0 := by
  classical
  have hGnt : Nontrivial (⨁ i, A i) := nontrivial_directSum fun i ↦ (hsis i).1
  constructor
  · intro hGsis i j; by_contra hno; push Not at hno
    let S : Set ι := {s : ι | ∃ f : A i →+ A s, f ≠ 0}
    let H : AddSubgroup (⨁ s, A s) := ⨆ s ∈ S, (DirectSum.of A s).range
    obtain ⟨hHb, hHt⟩ := iSup_hom_set_ne_bot_ne_top (hsis i).1 (hsis j).1 hno
    have hHsi : IsStronglyInvariant H :=
      isStronglyInvariant_iSup_hom_set i fun s _ hsS _ α hcomp ↦ by
        let soc : AddSubgroup (A s) := aSocle (A i) (A s)
        have hsoc_top : soc = ⊤ :=
          ((hsis s).2 soc (isStronglyInvariant_aSocle (A i) (A s))).resolve_left
            (aSocle_ne_bot_of_exists_hom_ne_zero hsS)
        have hsoc_le_ker : soc ≤ α.ker := by
          refine iSup_le fun f _ ⟨z, hz_eq⟩ ↦ ?_; subst hz_eq
          exact DFunLike.congr_fun (hcomp f) z
        ext a; exact hsoc_le_ker (by rw [hsoc_top]; trivial : a ∈ soc)
    rcases hGsis.2 H hHsi with h | h <;> [exact hHb h; exact hHt h]
  · intro hhom; refine ⟨hGnt, fun H hHsi ↦ ?_⟩
    by_cases hHb : H = ⊥
    · exact Or.inl hHb
    · right
      obtain ⟨i, hi⟩ : ∃ i : ι, H.comap (DirectSum.of A i) ≠ ⊥ := by
        by_contra hno; push Not at hno; apply hHb
        rw [eq_iSup_inf_of_of_isFullyInvariant hHsi.isFullyInvariant, eq_bot_iff]
        refine iSup_le fun i ↦ ?_; rintro _ ⟨hx, a, rfl⟩
        rw [show a = 0 from (hno i).le hx, map_zero]; rfl
      have hi_top : H.comap (DirectSum.of A i) = ⊤ :=
        ((hsis i).2 _ (isStronglyInvariant_comap_directSum hHsi i)).resolve_left hi
      rw [eq_top_iff]; intro x _; rw [← DFinsupp.sum_single (f := x)]
      refine sum_mem fun k _ ↦ ?_
      have hk_top : H.comap (DirectSum.of A k) = ⊤ := by
        obtain ⟨f, hf⟩ := hhom i k
        obtain ⟨a, ha⟩ : ∃ a : A i, f a ≠ 0 := by
          by_contra hno; push Not at hno; exact hf (DFunLike.ext _ _ hno)
        have haH : DirectSum.of A i a ∈ H := by
          change a ∈ H.comap (DirectSum.of A i); rw [hi_top]; trivial
        have hmem := directSum_mem_of_hom hHsi f haH
        have hk_b : H.comap (DirectSum.of A k) ≠ ⊥ := fun hbot ↦ by
          have hfa : f a ∈ H.comap (DirectSum.of A k) := hmem
          rw [hbot, AddSubgroup.mem_bot] at hfa; exact ha hfa
        exact ((hsis k).2 _ (isStronglyInvariant_comap_directSum hHsi k)).resolve_left hk_b
      exact (by rw [hk_top]; trivial : x k ∈ H.comap (DirectSum.of A k))

/-- Corollary 2.27 (`main.tex:564-565`, si-simple): If $G$ is si-simple and $|\iota| \ge 2$, then
$\bigoplus_{i \in \iota} G$ is si-simple. -/
theorem IsSISimple.directSum {ι G : Type*} [Nontrivial ι] [AddCommGroup G]
    (h : IsSISimple G) :
    IsSISimple (⨁ _ : ι, G) :=
  (isSISimple_directSum_iff (fun _ ↦ h)).mpr fun _ _ ↦ ⟨AddMonoidHom.id G, fun h0 ↦ by
    have : Nontrivial G := h.1
    obtain ⟨g, hg0⟩ := exists_ne (0 : G); exact hg0 (DFunLike.congr_fun h0 g)⟩

/-- Corollary 2.27 (`main.tex:564-565`, s-irreducible): If $G$ is s-irreducible torsion-free and
$|\iota| \ge 2$, then $\bigoplus_{i \in \iota} G$ is s-irreducible. -/
theorem IsStronglyIrreducible.directSum {ι G : Type*} [Nontrivial ι]
    [AddCommGroup G] (h : IsStronglyIrreducible G) :
    IsStronglyIrreducible (⨁ _ : ι, G) :=
  (isStronglyIrreducible_directSum_iff (fun _ ↦ h)).mpr fun _ _ ↦ ⟨AddMonoidHom.id G, fun h0 ↦ by
    have : Nontrivial G := h.1
    obtain ⟨g, hg0⟩ := exists_ne (0 : G); exact hg0 (DFunLike.congr_fun h0 g)⟩

/-- Corollary 2.27 (`main.tex:564-565`, ISI): If $G$ is an ISI-group and $|\iota| \ge 2$, then
$\bigoplus_{i \in \iota} G$ is an ISI-group. -/
theorem IsISI.directSum {ι G : Type*} [Nontrivial ι] [AddCommGroup G]
    (h : IsISI G) :
    IsISI (⨁ _ : ι, G) := by
  classical
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hnt : Nontrivial (⨁ _ : ι, G) := nontrivial_directSum fun _ ↦ h.1
  have hcomp_eq : ∀ {U : AddSubgroup (⨁ _ : ι, G)}, IsStronglyInvariant U →
      ∀ i j : ι, U.comap (DirectSum.of (fun _ : ι ↦ G) i) =
        U.comap (DirectSum.of (fun _ : ι ↦ G) j) := by
    intro U hUsi i j; ext g
    let φ : ∀ p q : ι, (⨁ _ : ι, G) →+ (⨁ _ : ι, G) := fun p q ↦
      (DirectSum.of (fun _ : ι ↦ G) q).comp
        (DirectSum.component ℤ ι (fun _ : ι ↦ G) p).toAddMonoidHom
    have hdir : ∀ p q : ι, φ p q (DirectSum.of (fun _ : ι ↦ G) p g) =
        DirectSum.of (fun _ : ι ↦ G) q g := fun p q ↦ by
      dsimp [φ]; erw [DirectSum.component.lof_self]
    exact ⟨fun hg ↦ (hdir i j ▸ (isFullyInvariant_iff U).mp hUsi.isFullyInvariant (φ i j) hg :
        DirectSum.of (fun _ : ι ↦ G) j g ∈ U),
      fun hg ↦ (hdir j i ▸ (isFullyInvariant_iff U).mp hUsi.isFullyInvariant (φ j i) hg :
        DirectSum.of (fun _ : ι ↦ G) i g ∈ U)⟩
  have hU_eq : ∀ {U : AddSubgroup (⨁ _ : ι, G)}, IsStronglyInvariant U →
      U = ⨆ i : ι, (U.comap (DirectSum.of (fun _ : ι ↦ G) i₀)).map
        (DirectSum.of (fun _ : ι ↦ G) i) := by
    intro U hUsi; refine le_antisymm ?_ ?_
    · nth_rw 1 [eq_iSup_inf_of_of_isFullyInvariant hUsi.isFullyInvariant]
      refine iSup_le fun i ↦ ?_; rintro _ ⟨hx, a, rfl⟩
      exact AddSubgroup.mem_iSup_of_mem i
        (AddSubgroup.mem_map_of_mem _ ((hcomp_eq hUsi i i₀).le hx))
    · refine iSup_le fun i ↦ ?_; rintro _ ⟨a, ha, rfl⟩
      change a ∈ U.comap (DirectSum.of (fun _ : ι ↦ G) i); rw [← hcomp_eq hUsi i₀ i]; exact ha
  refine ⟨hnt, fun U₁ U₂ hU₁ h1b h1t hU₂ h2b h2t ↦ ?_⟩
  have hSb : ∀ (U : AddSubgroup (⨁ _ : ι, G)), IsStronglyInvariant U → U ≠ ⊥ →
      U.comap (DirectSum.of (fun _ : ι ↦ G) i₀) ≠ ⊥ := fun U hU hUb hbot ↦ hUb (by
    rw [hU_eq hU, hbot]; simp only [AddSubgroup.map_bot, iSup_bot])
  have hSt : ∀ (U : AddSubgroup (⨁ _ : ι, G)), IsStronglyInvariant U → U ≠ ⊤ →
      U.comap (DirectSum.of (fun _ : ι ↦ G) i₀) ≠ ⊤ := fun U hU hUt htop ↦ hUt (by
    rw [hU_eq hU, eq_top_iff]; intro x _; rw [← DFinsupp.sum_single (f := x)]
    refine sum_mem fun i _ ↦ AddSubgroup.mem_iSup_of_mem i (AddSubgroup.mem_map_of_mem _
      (by change x i ∈ U.comap (DirectSum.of (fun _ : ι ↦ G) i₀); rw [htop]; trivial)))
  have hSeq := eq_of_isISI_of_proper h
    (isStronglyInvariant_comap_directSum hU₁ i₀) (hSb U₁ hU₁ h1b) (hSt U₁ hU₁ h1t)
    (isStronglyInvariant_comap_directSum hU₂ i₀) (hSb U₂ hU₂ h2b) (hSt U₂ hU₂ h2t)
  have hUeq : U₁ = U₂ := (hU_eq hU₁).trans (hSeq ▸ (hU_eq hU₂).symm)
  rw [hUeq]; exact ⟨AddEquiv.refl _⟩

end DirectSums

section DirectProducts

private lemma eq_prod_comap_of_isFullyInvariant {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {U : AddSubgroup (A × B)} (hU : IsFullyInvariant U) :
    U = (U.comap (AddMonoidHom.inl A B)).prod (U.comap (AddMonoidHom.inr A B)) := by
  ext ⟨a, b⟩
  refine ⟨fun hab ↦ ⟨(isFullyInvariant_iff U).mp hU
      ((AddMonoidHom.inl A B).comp (AddMonoidHom.fst A B)) hab,
    (isFullyInvariant_iff U).mp hU
      ((AddMonoidHom.inr A B).comp (AddMonoidHom.snd A B)) hab⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
  rw [show (a, b) = (a, 0) + (0, b) from Prod.ext (add_zero a).symm (zero_add b).symm]
  exact U.add_mem ha hb

private lemma isStronglyInvariant_comap_inl {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {U : AddSubgroup (A × B)} (hU : IsStronglyInvariant U) :
    IsStronglyInvariant (U.comap (AddMonoidHom.inl A B)) := by
  rw [isStronglyInvariant_iff]; intro ψ ⟨a, ha⟩
  let compA : U →+ U.comap (AddMonoidHom.inl A B) :=
    { toFun := fun x ↦ ⟨x.1.1, (isFullyInvariant_iff U).mp hU.isFullyInvariant
        ((AddMonoidHom.inl A B).comp (AddMonoidHom.fst A B)) x.2⟩
      map_zero' := Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }
  have hm := (isStronglyInvariant_iff U).mp hU
    ((AddMonoidHom.inl A B).comp (ψ.comp compA)) ⟨(a, 0), ha⟩
  change (ψ ⟨a, ha⟩, 0) ∈ U; change (ψ (compA ⟨(a, 0), ha⟩), 0) ∈ U at hm
  rwa [show compA ⟨(a, 0), ha⟩ = ⟨a, ha⟩ from Subtype.ext rfl] at hm

private lemma isStronglyInvariant_comap_inr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {U : AddSubgroup (A × B)} (hU : IsStronglyInvariant U) :
    IsStronglyInvariant (U.comap (AddMonoidHom.inr A B)) := by
  rw [isStronglyInvariant_iff]; intro ψ ⟨b, hb⟩
  let compB : U →+ U.comap (AddMonoidHom.inr A B) :=
    { toFun := fun x ↦ ⟨x.1.2, (isFullyInvariant_iff U).mp hU.isFullyInvariant
        ((AddMonoidHom.inr A B).comp (AddMonoidHom.snd A B)) x.2⟩
      map_zero' := Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }
  have hm := (isStronglyInvariant_iff U).mp hU
    ((AddMonoidHom.inr A B).comp (ψ.comp compB)) ⟨(0, b), hb⟩
  change (0, ψ ⟨b, hb⟩) ∈ U; change (0, ψ (compB ⟨(0, b), hb⟩)) ∈ U at hm
  rwa [show compB ⟨(0, b), hb⟩ = ⟨b, hb⟩ from Subtype.ext rfl] at hm

private lemma prod_eq_bot_iff {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (H : AddSubgroup A) (F : AddSubgroup B) : H.prod F = ⊥ ↔ H = ⊥ ∧ F = ⊥ := by
  refine ⟨fun h ↦ ⟨eq_bot_iff.mpr fun a ha ↦ ?_, eq_bot_iff.mpr fun b hb ↦ ?_⟩,
    by rintro ⟨rfl, rfl⟩; ext ⟨a, b⟩; simp⟩
  · have hm : (a, (0 : B)) ∈ H.prod F := ⟨ha, F.zero_mem⟩
    rw [h, AddSubgroup.mem_bot] at hm; exact congrArg Prod.fst hm
  · have hm : ((0 : A), b) ∈ H.prod F := ⟨H.zero_mem, hb⟩
    rw [h, AddSubgroup.mem_bot] at hm; exact congrArg Prod.snd hm

private lemma prod_eq_top_iff {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (H : AddSubgroup A) (F : AddSubgroup B) : H.prod F = ⊤ ↔ H = ⊤ ∧ F = ⊤ :=
  ⟨fun h ↦ ⟨eq_top_iff.mpr fun a _ ↦ ((by rw [h]; trivial : (a, (0 : B)) ∈ H.prod F)).1,
    eq_top_iff.mpr fun b _ ↦ ((by rw [h]; trivial : ((0 : A), b) ∈ H.prod F)).2⟩,
    by rintro ⟨rfl, rfl⟩; ext ⟨a, b⟩; simp⟩

private lemma aSocle_comap_inl_le_comap_inr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {U : AddSubgroup (A × B)} (hU : IsStronglyInvariant U) :
    aSocle (U.comap (AddMonoidHom.inl A B)) B ≤ U.comap (AddMonoidHom.inr A B) := by
  refine iSup_le fun f _ ⟨k, hk⟩ ↦ ?_; subst hk
  let projA : U →+ U.comap (AddMonoidHom.inl A B) :=
    { toFun := fun u ↦ ⟨u.1.1, (isFullyInvariant_iff U).mp hU.isFullyInvariant
        ((AddMonoidHom.inl A B).comp (AddMonoidHom.fst A B)) u.2⟩
      map_zero' := Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }
  have hm := (isStronglyInvariant_iff U).mp hU
    ((AddMonoidHom.inr A B).comp (f.comp projA)) ⟨(k.1, 0), k.2⟩
  change (0, f k) ∈ U; change (0, f (projA ⟨(k.1, 0), k.2⟩)) ∈ U at hm
  rwa [show projA ⟨(k.1, 0), k.2⟩ = k from Subtype.ext rfl] at hm

private lemma aSocle_comap_inr_le_comap_inl {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {U : AddSubgroup (A × B)} (hU : IsStronglyInvariant U) :
    aSocle (U.comap (AddMonoidHom.inr A B)) A ≤ U.comap (AddMonoidHom.inl A B) := by
  refine iSup_le fun f _ ⟨k, hk⟩ ↦ ?_; subst hk
  let projB : U →+ U.comap (AddMonoidHom.inr A B) :=
    { toFun := fun u ↦ ⟨u.1.2, (isFullyInvariant_iff U).mp hU.isFullyInvariant
        ((AddMonoidHom.inr A B).comp (AddMonoidHom.snd A B)) u.2⟩
      map_zero' := Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }
  have hm := (isStronglyInvariant_iff U).mp hU
    ((AddMonoidHom.inl A B).comp (f.comp projB)) ⟨(0, k.1), k.2⟩
  change (f k, 0) ∈ U; change (f (projB ⟨(0, k.1), k.2⟩), 0) ∈ U at hm
  rwa [show projB ⟨(0, k.1), k.2⟩ = k from Subtype.ext rfl] at hm

private lemma aSocle_le_comap_inr_of_comap_inl_eq_top {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] {U : AddSubgroup (A × B)} (hU : IsStronglyInvariant U)
    (htop : U.comap (AddMonoidHom.inl A B) = ⊤) :
    aSocle A B ≤ U.comap (AddMonoidHom.inr A B) := by
  refine iSup_le fun f _ ⟨a, ha⟩ ↦ ?_; subst ha
  have haU : (a, (0 : B)) ∈ U := by change a ∈ U.comap (AddMonoidHom.inl A B); rw [htop]; trivial
  exact (isStronglyInvariant_iff U).mp hU
    ((AddMonoidHom.inr A B).comp (f.comp ((AddMonoidHom.fst A B).comp U.subtype))) ⟨(a, 0), haU⟩

private lemma aSocle_le_comap_inl_of_comap_inr_eq_top {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] {U : AddSubgroup (A × B)} (hU : IsStronglyInvariant U)
    (htop : U.comap (AddMonoidHom.inr A B) = ⊤) :
    aSocle B A ≤ U.comap (AddMonoidHom.inl A B) := by
  refine iSup_le fun f _ ⟨b, hb⟩ ↦ ?_; subst hb
  have hbU : ((0 : A), b) ∈ U := by change b ∈ U.comap (AddMonoidHom.inr A B); rw [htop]; trivial
  exact (isStronglyInvariant_iff U).mp hU
    ((AddMonoidHom.inl A B).comp (f.comp ((AddMonoidHom.snd A B).comp U.subtype))) ⟨(0, b), hbU⟩

private lemma aSocle_top_eq_aSocle {A B : Type*} [AddCommGroup A] [AddCommGroup B] :
    aSocle (⊤ : AddSubgroup A) B = aSocle A B :=
  le_antisymm
    (iSup_le fun f _ ⟨x, hx⟩ ↦ hx ▸
      AddSubgroup.mem_iSup_of_mem (f.comp AddSubgroup.topEquiv.symm.toAddMonoidHom) ⟨x.1, rfl⟩)
    (iSup_le fun f _ ⟨a, ha⟩ ↦ ha ▸
      AddSubgroup.mem_iSup_of_mem (f.comp AddSubgroup.topEquiv.toAddMonoidHom)
        ⟨⟨a, trivial⟩, rfl⟩)

/-- Case (a) of Proposition 2.26 (`main.tex:539-543`): If $A$ and $B$ are si-simple with
$\mathrm{Hom}(A, B) \ne 0$ and $\mathrm{Hom}(B, A) \ne 0$, then $A \times B$ is si-simple and hence
an ISI-group. -/
theorem isISI_prod_of_isSISimple {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : IsSISimple A) (hB : IsSISimple B)
    (hAB : ∃ f : A →+ B, f ≠ 0) (hBA : ∃ g : B →+ A, g ≠ 0) :
    IsISI (A × B) := by
  have : Nontrivial A := hA.1
  refine IsSISimple.isISI ⟨nontrivial_prod_left, fun U hUsi ↦ ?_⟩
  by_cases hUb : U = ⊥
  · exact Or.inl hUb
  · right
    have hdecomp := eq_prod_comap_of_isFullyInvariant hUsi.isFullyInvariant
    have hUAb : U.comap (AddMonoidHom.inl A B) ≠ ⊥ := fun hbot ↦ by
      have hUBb : U.comap (AddMonoidHom.inr A B) ≠ ⊥ := fun h2 ↦
        hUb (hdecomp.trans ((prod_eq_bot_iff _ _).mpr ⟨hbot, h2⟩))
      have hUBt := (hB.2 _ (isStronglyInvariant_comap_inr hUsi)).resolve_left hUBb
      have hle := aSocle_le_comap_inl_of_comap_inr_eq_top hUsi hUBt
      rw [hbot, le_bot_iff] at hle; exact aSocle_ne_bot_of_exists_hom_ne_zero hBA hle
    have hUAt := (hA.2 _ (isStronglyInvariant_comap_inl hUsi)).resolve_left hUAb
    have hUBb : U.comap (AddMonoidHom.inr A B) ≠ ⊥ := fun hbot ↦ by
      have hle := aSocle_le_comap_inr_of_comap_inl_eq_top hUsi hUAt
      rw [hbot, le_bot_iff] at hle; exact aSocle_ne_bot_of_exists_hom_ne_zero hAB hle
    have hUBt := (hB.2 _ (isStronglyInvariant_comap_inr hUsi)).resolve_left hUBb
    exact hdecomp.trans ((prod_eq_top_iff _ _).mpr ⟨hUAt, hUBt⟩)

/-- Case (b) sufficiency of Proposition 2.26 (`main.tex:539-543`): If $A$ and $B$ are
non-si-simple ISI-groups with proper nonzero si-subgroups $H < A$ and $F < B$ satisfying
$S_H(B) = F$, $S_F(A) = H$, $S_A(B) = B$, and $S_B(A) = A$, then $A \times B$ is an ISI-group. -/
theorem isISI_prod_of_not_isSISimple_of_aSocle {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : IsISI A) (hB : IsISI B)
    {H : AddSubgroup A} (hH : IsStronglyInvariant H) (hHb : H ≠ ⊥) (hHt : H ≠ ⊤)
    {F : AddSubgroup B} (hF : IsStronglyInvariant F) (hFb : F ≠ ⊥) (hFt : F ≠ ⊤)
    (hHB : aSocle H B = F) (hFA : aSocle F A = H)
    (hAB : aSocle A B = ⊤) (hBA : aSocle B A = ⊤) :
    IsISI (A × B) := by
  have : Nontrivial A := hA.1; have : Nontrivial B := hB.1
  have huniq : ∀ U : AddSubgroup (A × B), IsStronglyInvariant U → U ≠ ⊥ → U ≠ ⊤ →
      U = H.prod F := fun U hUsi hUb hUt ↦ by
    have hdecomp := eq_prod_comap_of_isFullyInvariant hUsi.isFullyInvariant
    have hUAsi := isStronglyInvariant_comap_inl hUsi
    have hUBsi := isStronglyInvariant_comap_inr hUsi
    have hUAb : U.comap (AddMonoidHom.inl A B) ≠ ⊥ := fun hbot ↦ by
      have hUBb : U.comap (AddMonoidHom.inr A B) ≠ ⊥ := fun h2 ↦
        hUb (hdecomp.trans ((prod_eq_bot_iff _ _).mpr ⟨hbot, h2⟩))
      by_cases hUBt : U.comap (AddMonoidHom.inr A B) = ⊤
      · have hle := aSocle_le_comap_inl_of_comap_inr_eq_top hUsi hUBt
        rw [hBA, hbot, top_le_iff] at hle; exact top_ne_bot hle.symm
      · have hUB_eq := eq_of_isISI_of_proper hB hUBsi hUBb hUBt hF hFb hFt
        have hle := aSocle_comap_inr_le_comap_inl hUsi
        rw [hUB_eq, hFA, hbot, le_bot_iff] at hle; exact hHb hle
    have hUBb : U.comap (AddMonoidHom.inr A B) ≠ ⊥ := fun hbot ↦ by
      by_cases hUAt : U.comap (AddMonoidHom.inl A B) = ⊤
      · have hle := aSocle_le_comap_inr_of_comap_inl_eq_top hUsi hUAt
        rw [hAB, hbot, top_le_iff] at hle; exact top_ne_bot hle.symm
      · have hUA_eq := eq_of_isISI_of_proper hA hUAsi hUAb hUAt hH hHb hHt
        have hle := aSocle_comap_inl_le_comap_inr hUsi
        rw [hUA_eq, hHB, hbot, le_bot_iff] at hle; exact hFb hle
    have hUAt : U.comap (AddMonoidHom.inl A B) ≠ ⊤ := fun htop ↦ by
      have hle := aSocle_le_comap_inr_of_comap_inl_eq_top hUsi htop
      rw [hAB, top_le_iff] at hle
      exact hUt (hdecomp.trans ((prod_eq_top_iff _ _).mpr ⟨htop, hle⟩))
    have hUBt : U.comap (AddMonoidHom.inr A B) ≠ ⊤ := fun htop ↦ by
      have hle := aSocle_le_comap_inl_of_comap_inr_eq_top hUsi htop
      rw [hBA, top_le_iff] at hle
      exact hUt (hdecomp.trans ((prod_eq_top_iff _ _).mpr ⟨hle, htop⟩))
    rw [hdecomp, eq_of_isISI_of_proper hA hUAsi hUAb hUAt hH hHb hHt,
      eq_of_isISI_of_proper hB hUBsi hUBb hUBt hF hFb hFt]
  refine ⟨nontrivial_prod_left, fun U₁ U₂ hU₁ h1b h1t hU₂ h2b h2t ↦ ?_⟩
  rw [huniq U₁ hU₁ h1b h1t, huniq U₂ hU₂ h2b h2t]; exact ⟨AddEquiv.refl _⟩

/-- Proposition 2.26 (`main.tex:539-543`, non-si-simple iff): When neither $A$ nor $B$ is
si-simple, with proper nonzero si-subgroups $H < A$ and $F < B$, $A \times B$ is an ISI-group if
and only if $S_H(B) = F$, $S_F(A) = H$, $S_A(B) = B$, and $S_B(A) = A$. -/
theorem isISI_prod_of_non_siSimple_iff {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : IsISI A) (hB : IsISI B)
    {H : AddSubgroup A} (hH : IsStronglyInvariant H) (hHb : H ≠ ⊥) (hHt : H ≠ ⊤)
    {F : AddSubgroup B} (hF : IsStronglyInvariant F) (hFb : F ≠ ⊥) (hFt : F ≠ ⊤) :
    IsISI (A × B) ↔
      aSocle H B = F ∧ aSocle F A = H ∧ aSocle A B = ⊤ ∧ aSocle B A = ⊤ := by
  refine ⟨fun hISI ↦ ?_, fun ⟨hHB, hFA, hAB, hBA⟩ ↦
    isISI_prod_of_not_isSISimple_of_aSocle hA hB hH hHb hHt hF hFb hFt hHB hFA hAB hBA⟩
  let U₁ : AddSubgroup (A × B) := H.prod (aSocle H B)
  have hU₁si : IsStronglyInvariant U₁ := isStronglyInvariant_prod_aSocle hH
  have hU₁b : U₁ ≠ ⊥ := fun hbot ↦ hHb ((prod_eq_bot_iff H _).mp hbot).1
  have hU₁t : U₁ ≠ ⊤ := fun htop ↦ hHt ((prod_eq_top_iff H _).mp htop).1
  let sw : (B × A) ≃+ (A × B) := AddEquiv.prodComm
  let U₂ : AddSubgroup (A × B) := (F.prod (aSocle F A)).map sw.toAddMonoidHom
  have hU₂_eq : U₂ = (aSocle F A).prod F := by
    ext ⟨a, b⟩; refine ⟨?_, fun ⟨ha, hb⟩ ↦ ⟨(b, a), ⟨hb, ha⟩, rfl⟩⟩
    rintro ⟨⟨b', a'⟩, ⟨hb', ha'⟩, heq⟩
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    change a' = a at h1; change b' = b at h2; exact ⟨h1 ▸ ha', h2 ▸ hb'⟩
  have hU₂si : IsStronglyInvariant U₂ := (isStronglyInvariant_prod_aSocle hF).map_addEquiv sw
  have hU₂b : U₂ ≠ ⊥ := by rw [hU₂_eq]; exact fun hbot ↦ hFb ((prod_eq_bot_iff _ F).mp hbot).2
  have hU₂t : U₂ ≠ ⊤ := by rw [hU₂_eq]; exact fun htop ↦ hFt ((prod_eq_top_iff _ F).mp htop).2
  have h12 : U₁ = (aSocle F A).prod F :=
    hU₂_eq ▸ eq_of_isISI_of_proper hISI hU₁si hU₁b hU₁t hU₂si hU₂b hU₂t
  have hFA : aSocle F A = H := by
    ext a; simpa only [U₁, AddSubgroup.mem_prod, AddSubgroup.zero_mem, and_true, eq_iff_iff] using
      (congrArg (fun S : AddSubgroup (A × B) ↦ (a, (0 : B)) ∈ S) h12).symm
  have hHB : aSocle H B = F := by
    ext b; simpa only [U₁, AddSubgroup.mem_prod, AddSubgroup.zero_mem, true_and, eq_iff_iff] using
      congrArg (fun S : AddSubgroup (A × B) ↦ ((0 : A), b) ∈ S) h12
  have hAB : aSocle A B = ⊤ := by
    by_contra hABt
    let W₁ : AddSubgroup (A × B) := (⊤ : AddSubgroup A).prod (aSocle A B)
    have hW₁si : IsStronglyInvariant W₁ := by
      change IsStronglyInvariant ((⊤ : AddSubgroup A).prod (aSocle A B))
      rw [← aSocle_top_eq_aSocle]; exact isStronglyInvariant_prod_aSocle isStronglyInvariant_top
    have hW₁b : W₁ ≠ ⊥ := fun hbot ↦ by
      have : Nontrivial A := hA.1
      exact top_ne_bot ((prod_eq_bot_iff (⊤ : AddSubgroup A) _).mp hbot).1
    have hW₁t : W₁ ≠ ⊤ := fun htop ↦ hABt ((prod_eq_top_iff (⊤ : AddSubgroup A) _).mp htop).2
    have hW1U1 := eq_of_isISI_of_proper hISI hW₁si hW₁b hW₁t hU₁si hU₁b hU₁t
    apply hHt; ext a
    have hm : (a, (0 : B)) ∈ U₁ := by rw [← hW1U1]; exact ⟨trivial, (aSocle A B).zero_mem⟩
    exact ⟨fun _ ↦ trivial, fun _ ↦ hm.1⟩
  have hBA : aSocle B A = ⊤ := by
    by_contra hBAt
    let W₂ : AddSubgroup (A × B) :=
      ((⊤ : AddSubgroup B).prod (aSocle (⊤ : AddSubgroup B) A)).map sw.toAddMonoidHom
    have hW₂_eq : W₂ = (aSocle B A).prod (⊤ : AddSubgroup B) := by
      ext ⟨a, b⟩
      refine ⟨?_, fun ⟨ha, _⟩ ↦
        ⟨(b, a), ⟨trivial, (aSocle_top_eq_aSocle (A := B) (B := A)).symm ▸ ha⟩, rfl⟩⟩
      rintro ⟨⟨b', a'⟩, ⟨_, ha'⟩, heq⟩
      have h1 := congrArg Prod.fst heq; change a' = a at h1
      exact ⟨h1 ▸ ((aSocle_top_eq_aSocle (A := B) (B := A)) ▸ ha'), trivial⟩
    have hW₂si : IsStronglyInvariant W₂ :=
      (isStronglyInvariant_prod_aSocle isStronglyInvariant_top).map_addEquiv sw
    have hW₂b : W₂ ≠ ⊥ := by
      rw [hW₂_eq]; intro hbot; have : Nontrivial B := hB.1
      exact top_ne_bot ((prod_eq_bot_iff _ (⊤ : AddSubgroup B)).mp hbot).2
    have hW₂t : W₂ ≠ ⊤ := by
      rw [hW₂_eq]; exact fun htop ↦ hBAt ((prod_eq_top_iff _ (⊤ : AddSubgroup B)).mp htop).1
    have hW2U1 := hW₂_eq ▸ eq_of_isISI_of_proper hISI hW₂si hW₂b hW₂t hU₁si hU₁b hU₁t
    apply hFt; ext b
    have hm : ((0 : A), b) ∈ U₁ := by rw [← hW2U1]; exact ⟨(aSocle B A).zero_mem, trivial⟩
    exact ⟨fun _ ↦ trivial, fun _ ↦ hHB ▸ hm.2⟩
  exact ⟨hHB, hFA, hAB, hBA⟩

/-- Case (c) sufficiency of Proposition 2.26 (`main.tex:539-543`): If $A$ is si-simple, $B$ is a
non-si-simple ISI-group with proper nonzero si-subgroup $F < B$, $\mathrm{Hom}(B, A) \ne 0$,
$S_A(B) = F$, and $S_F(A) = A$, then $A \times B$ is an ISI-group. -/
theorem isISI_prod_of_isSISimple_of_not_isSISimple {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : IsSISimple A) (hB : IsISI B) (hBA : ∃ g : B →+ A, g ≠ 0)
    {F : AddSubgroup B} (hF : IsStronglyInvariant F) (hFb : F ≠ ⊥) (hFt : F ≠ ⊤)
    (hAB : aSocle A B = F) (hFA : aSocle F A = ⊤) :
    IsISI (A × B) := by
  have : Nontrivial A := hA.1
  have huniq : ∀ U : AddSubgroup (A × B), IsStronglyInvariant U → U ≠ ⊥ → U ≠ ⊤ →
      U = (⊤ : AddSubgroup A).prod F := fun U hUsi hUb hUt ↦ by
    have hdecomp := eq_prod_comap_of_isFullyInvariant hUsi.isFullyInvariant
    have hUAsi := isStronglyInvariant_comap_inl hUsi
    have hUBsi := isStronglyInvariant_comap_inr hUsi
    have hUAb : U.comap (AddMonoidHom.inl A B) ≠ ⊥ := fun hbot ↦ by
      have hUBb : U.comap (AddMonoidHom.inr A B) ≠ ⊥ := fun h2 ↦
        hUb (hdecomp.trans ((prod_eq_bot_iff _ _).mpr ⟨hbot, h2⟩))
      by_cases hUBt : U.comap (AddMonoidHom.inr A B) = ⊤
      · have hle := aSocle_le_comap_inl_of_comap_inr_eq_top hUsi hUBt
        rw [hbot, le_bot_iff] at hle; exact aSocle_ne_bot_of_exists_hom_ne_zero hBA hle
      · have hUB_eq := eq_of_isISI_of_proper hB hUBsi hUBb hUBt hF hFb hFt
        have hle := aSocle_comap_inr_le_comap_inl hUsi
        rw [hUB_eq, hFA, hbot, top_le_iff] at hle; exact top_ne_bot hle.symm
    have hUAt := (hA.2 _ hUAsi).resolve_left hUAb
    have hUBb : U.comap (AddMonoidHom.inr A B) ≠ ⊥ := fun hbot ↦ by
      have hle := aSocle_le_comap_inr_of_comap_inl_eq_top hUsi hUAt
      rw [hAB, hbot, le_bot_iff] at hle; exact hFb hle
    have hUBt : U.comap (AddMonoidHom.inr A B) ≠ ⊤ := fun htop ↦
      hUt (hdecomp.trans ((prod_eq_top_iff _ _).mpr ⟨hUAt, htop⟩))
    rw [hdecomp, hUAt, eq_of_isISI_of_proper hB hUBsi hUBb hUBt hF hFb hFt]
  refine ⟨nontrivial_prod_left, fun U₁ U₂ hU₁ h1b h1t hU₂ h2b h2t ↦ ?_⟩
  rw [huniq U₁ hU₁ h1b h1t, huniq U₂ hU₂ h2b h2t]; exact ⟨AddEquiv.refl _⟩

private theorem isSISimple_int : IsSISimple ℤ := by
  rw [isSISimple_iff_forall_homSubgroup_eq_top]; refine ⟨inferInstance, fun S hSb ↦ ?_⟩
  obtain ⟨g, hg⟩ := @IsAddCyclic.exists_generator S _ (AddSubgroup.isAddCyclic S)
  have hg0 : (g : ℤ) ≠ 0 := fun h0 ↦ hSb (eq_bot_iff.mpr fun x hx ↦ by
    obtain ⟨k, hk⟩ := hg ⟨x, hx⟩
    have hval : k * (g : ℤ) = x := by simpa [zsmul_eq_mul] using congrArg Subtype.val hk
    rw [← hval, h0, mul_zero]; rfl)
  let φ : S →+ ℤ :=
    { toFun := fun s ↦ (s : ℤ) / (g : ℤ)
      map_zero' := Int.zero_ediv (g : ℤ)
      map_add' := fun s₁ s₂ ↦ by
        obtain ⟨k₁, hk₁⟩ := hg s₁; obtain ⟨k₂, hk₂⟩ := hg s₂
        have h1 : (s₁ : ℤ) = k₁ * (g : ℤ) := by
          simpa [zsmul_eq_mul] using (congrArg Subtype.val hk₁).symm
        have h2 : (s₂ : ℤ) = k₂ * (g : ℤ) := by
          simpa [zsmul_eq_mul] using (congrArg Subtype.val hk₂).symm
        change ((s₁ : ℤ) + (s₂ : ℤ)) / (g : ℤ) = (s₁ : ℤ) / (g : ℤ) + (s₂ : ℤ) / (g : ℤ)
        rw [h1, h2, ← add_mul, Int.mul_ediv_cancel _ hg0, Int.mul_ediv_cancel _ hg0,
          Int.mul_ediv_cancel _ hg0] }
  have h1 : (1 : ℤ) ∈ homSubgroup S :=
    (Int.ediv_self hg0 : φ g = 1) ▸ AddSubgroup.mem_iSup_of_mem φ ⟨g, rfl⟩
  rw [eq_top_iff]; intro m _; simpa using (homSubgroup S).zsmul_mem h1 m

private lemma zmod2_two_nsmul (x : ZMod 2) : (2 : ℕ) • x = 0 := by
  rw [nsmul_eq_mul]; exact (ZMod.natCast_self 2).symm ▸ zero_mul x

/-- Discrepancy witness for the unrestricted forward implication of Proposition 2.26
(`main.tex:539-543`): taking $A = \mathbb{Z}$ (si-simple) and
$B = (\mathbb{Z}/2\mathbb{Z}) \times \mathbb{Z}$ (non-si-simple ISI-group with unique proper
nonzero si-subgroup $F = (\mathbb{Z}/2\mathbb{Z}) \times \{0\}$), $A \times B$ is an ISI-group
with $\mathrm{Hom}(A, B) \ne 0$ and $\mathrm{Hom}(B, A) \ne 0$, yet $S_A(B) \ne F$ and
$S_F(A) \ne A$. -/
theorem exists_isISI_prod_violating_prop539 :
    IsSISimple ℤ ∧ IsISI (ZMod 2 × ℤ) ∧ ¬ IsSISimple (ZMod 2 × ℤ) ∧
      IsISI (ℤ × (ZMod 2 × ℤ)) ∧
      (∃ f : ℤ →+ ZMod 2 × ℤ, f ≠ 0) ∧ (∃ g : ZMod 2 × ℤ →+ ℤ, g ≠ 0) ∧
      ∃ F : AddSubgroup (ZMod 2 × ℤ),
        F = (⊤ : AddSubgroup (ZMod 2)).prod (⊥ : AddSubgroup ℤ) ∧
        IsStronglyInvariant F ∧ F ≠ ⊥ ∧ F ≠ ⊤ ∧
        (∀ S : AddSubgroup (ZMod 2 × ℤ),
          IsStronglyInvariant S → S ≠ ⊥ → S ≠ ⊤ → S = F) ∧
        aSocle ℤ (ZMod 2 × ℤ) ≠ F ∧ aSocle F ℤ ≠ ⊤ := by
  let B := ZMod 2 × ℤ
  let F : AddSubgroup B := (⊤ : AddSubgroup (ZMod 2)).prod (⊥ : AddSubgroup ℤ)
  have hFsi : IsStronglyInvariant F := by
    rw [isStronglyInvariant_iff]; intro ψ ⟨x, hx⟩
    have h2x : (2 : ℕ) • (⟨x, hx⟩ : F) = 0 := Subtype.ext <| Prod.ext (zmod2_two_nsmul x.1)
      (by change (2 : ℕ) • x.2 = 0; rw [(hx.2 : x.2 = 0), smul_zero])
    have h2ψ : (2 : ℕ) • (ψ ⟨x, hx⟩).2 = 0 :=
      congrArg Prod.snd (by rw [← map_nsmul, h2x, map_zero] : (2 : ℕ) • ψ ⟨x, hx⟩ = 0)
    rw [nsmul_eq_mul] at h2ψ; exact ⟨trivial, (mul_eq_zero.mp h2ψ).resolve_left (by norm_num)⟩
  have hFb : F ≠ ⊥ := fun hbot ↦ by
    have hm : ((1 : ZMod 2), (0 : ℤ)) ∈ F := ⟨trivial, rfl⟩
    rw [hbot, AddSubgroup.mem_bot] at hm; exact absurd (congrArg Prod.fst hm) (by decide)
  have hFt : F ≠ ⊤ := fun htop ↦
    one_ne_zero ((by rw [htop]; trivial : ((0 : ZMod 2), (1 : ℤ)) ∈ F).2)
  have hZ2sis : IsSISimple (ZMod 2) :=
    isSISimple_of_prime_nsmul_eq_zero Nat.prime_two zmod2_two_nsmul
  have hFuniq : ∀ S : AddSubgroup B, IsStronglyInvariant S → S ≠ ⊥ → S ≠ ⊤ → S = F := by
    intro S hSsi hSb hSt
    have hdecomp := eq_prod_comap_of_isFullyInvariant hSsi.isFullyInvariant
    have hS₂si := isStronglyInvariant_comap_inr hSsi
    rcases hZ2sis.2 _ (isStronglyInvariant_comap_inl hSsi) with h1bot | h1top
    · have hS₂b : S.comap (AddMonoidHom.inr (ZMod 2) ℤ) ≠ ⊥ := fun h2bot ↦
        hSb (hdecomp.trans ((prod_eq_bot_iff _ _).mpr ⟨h1bot, h2bot⟩))
      have hS₂t := (isSISimple_int.2 _ hS₂si).resolve_left hS₂b
      have h01 : ((0 : ZMod 2), (1 : ℤ)) ∈ S := by
        change (1 : ℤ) ∈ S.comap (AddMonoidHom.inr (ZMod 2) ℤ); rw [hS₂t]; trivial
      let ψ : S →+ B := (AddMonoidHom.inl (ZMod 2) ℤ).comp
        ((Int.castAddHom (ZMod 2)).comp ((AddMonoidHom.snd (ZMod 2) ℤ).comp S.subtype))
      have hmem := (isStronglyInvariant_iff S).mp hSsi ψ ⟨((0 : ZMod 2), (1 : ℤ)), h01⟩
      have hval : ψ ⟨((0 : ZMod 2), (1 : ℤ)), h01⟩ = ((1 : ZMod 2), (0 : ℤ)) := by simp [ψ]
      have h1S₁ : (1 : ZMod 2) ∈ S.comap (AddMonoidHom.inl (ZMod 2) ℤ) := by
        change ((1 : ZMod 2), (0 : ℤ)) ∈ S; rw [← hval]; exact hmem
      rw [h1bot, AddSubgroup.mem_bot] at h1S₁; exact absurd h1S₁ (by decide)
    · have hS₂t : S.comap (AddMonoidHom.inr (ZMod 2) ℤ) ≠ ⊤ := fun h2top ↦
        hSt (hdecomp.trans ((prod_eq_top_iff _ _).mpr ⟨h1top, h2top⟩))
      rw [hdecomp, h1top, (isSISimple_int.2 _ hS₂si).resolve_right hS₂t]
  have hBisi : IsISI B := ⟨inferInstance, fun S₁ S₂ hS₁ h1b h1t hS₂ h2b h2t ↦ by
    rw [hFuniq S₁ hS₁ h1b h1t, hFuniq S₂ hS₂ h2b h2t]; exact ⟨AddEquiv.refl _⟩⟩
  have hBnot : ¬ IsSISimple B := fun hsis ↦ by
    rcases hsis.2 F hFsi with h | h <;> [exact hFb h; exact hFt h]
  have hABisi : IsISI (ℤ × B) := by
    let G := ℤ × B
    let T' : AddSubgroup G :=
      (⊥ : AddSubgroup ℤ).prod ((⊤ : AddSubgroup (ZMod 2)).prod (⊥ : AddSubgroup ℤ))
    let R' : AddSubgroup G :=
      (⊤ : AddSubgroup ℤ).prod ((⊥ : AddSubgroup (ZMod 2)).prod (⊤ : AddSubgroup ℤ))
    have hmix : IsMixed G := ⟨fun htor ↦ by
        obtain ⟨n, _, hn⟩ := (htor ((1 : ℤ), ((0 : ZMod 2), (0 : ℤ)))).exists_nsmul_eq_zero
        have h1 : n • (1 : ℤ) = 0 := congrArg Prod.fst hn
        rw [nsmul_eq_mul, mul_one] at h1; omega,
      fun htf ↦ by
        have h2 : (2 : ℕ) • ((0 : ℤ), ((1 : ZMod 2), (0 : ℤ))) = (2 : ℕ) • 0 :=
          Prod.ext (smul_zero 2) (Prod.ext (zmod2_two_nsmul 1) (smul_zero 2))
        have h0 := htf.eq_of_nsmul_eq_nsmul_of_addCommute (by decide) (AddCommute.all _ _) h2
        exact absurd (congrArg (fun x : G ↦ x.2.1) h0) (by decide)⟩
    have hTR : IsCompl T' R' := by
      rw [isCompl_iff]
      refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun ⟨a, b, c⟩ ⟨⟨ha0, _, hc0⟩, ⟨_, hb0, _⟩⟩ ↦ by
          rw [AddSubgroup.mem_bot]; exact Prod.ext ha0 (Prod.ext hb0 hc0)),
        codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨a, b, c⟩ _ ↦
          AddSubgroup.mem_sup.mpr ⟨(0, b, 0), ⟨rfl, trivial, rfl⟩, (a, 0, c),
            ⟨trivial, rfl, trivial⟩, Prod.ext (zero_add a) (Prod.ext (add_zero b) (zero_add c))⟩)⟩
    have hTnt : Nontrivial T' := ⟨⟨0, ⟨(0, 1, 0), rfl, trivial, rfl⟩,
      fun h0 ↦ absurd (congrArg (fun x : T' ↦ x.1.2.1) h0) (by decide)⟩⟩
    have hT2 : ∀ x : T', 2 • x = 0 := fun ⟨⟨a, b, c⟩, ha, _, hc⟩ ↦ by
      change a = 0 at ha; change c = 0 at hc; subst ha hc
      exact Subtype.ext (Prod.ext (smul_zero 2) (Prod.ext (zmod2_two_nsmul b) (smul_zero 2)))
    let eR : (⨁ _ : Bool, ℤ) ≃+ R' :=
      { toFun := fun x ↦ ⟨(x false, 0, x true), trivial, rfl, trivial⟩
        invFun := fun y ↦ DirectSum.of (fun _ : Bool ↦ ℤ) false y.1.1 +
          DirectSum.of (fun _ : Bool ↦ ℤ) true y.1.2.2
        left_inv := fun x ↦ by ext i; cases i <;> simp [DirectSum.of_eq_of_ne]
        right_inv := fun y ↦ Subtype.ext <| Prod.ext (by simp [DirectSum.of_eq_of_ne])
          (Prod.ext y.2.2.1.symm (by simp [DirectSum.of_eq_of_ne]))
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (Prod.ext (add_zero 0).symm rfl)) }
    have hRtf : IsAddTorsionFree R' := by
      have hds_tf := isAddTorsionFree_directSum (A := fun _ : Bool ↦ ℤ) fun _ ↦ inferInstance
      exact ⟨fun _ hn _ _ _ hab ↦ eR.symm.injective (hds_tf.eq_of_nsmul_eq_nsmul_of_addCommute hn
        (AddCommute.all _ _) (by simpa only [map_nsmul] using congrArg eR.symm hab))⟩
    have h2R : nsmulSubgroup R' 2 ≠ ⊤ := fun htop ↦ by
      rcases (by rw [htop]; trivial : (⟨(1, 0, 0), trivial, rfl, trivial⟩ : R') ∈
          nsmulSubgroup R' 2) with ⟨y, hy⟩
      have h1 : 2 • y.1.1 = (1 : ℤ) := congrArg (fun z : R' ↦ z.1.1) hy
      rw [nsmul_eq_mul] at h1; omega
    exact (isISI_iff_of_isMixed hmix).mpr ⟨2, T', R', Nat.prime_two, hTR, hTnt, hT2,
      isSISimple_int.directSum.congr eR, hRtf, h2R⟩
  have hfAB : ∃ f : ℤ →+ B, f ≠ 0 := ⟨AddMonoidHom.inr (ZMod 2) ℤ, fun h0 ↦
    absurd (congrArg Prod.snd (DFunLike.congr_fun h0 1)) (by decide)⟩
  have hgBA : ∃ g : B →+ ℤ, g ≠ 0 := ⟨AddMonoidHom.snd (ZMod 2) ℤ, fun h0 ↦
    absurd (DFunLike.congr_fun h0 (0, 1)) (by decide)⟩
  have haSoc_ne_F : aSocle ℤ B ≠ F := fun heq ↦ by
    have hm : ((0 : ZMod 2), (1 : ℤ)) ∈ aSocle ℤ B :=
      AddSubgroup.mem_iSup_of_mem (AddMonoidHom.inr (ZMod 2) ℤ) ⟨1, rfl⟩
    rw [heq] at hm; exact one_ne_zero hm.2
  have haSoc_ne_top : aSocle F ℤ ≠ ⊤ := fun heq ↦ by
    have hle : aSocle F ℤ ≤ ⊥ := by
      refine iSup_le fun g _ ⟨x, hx⟩ ↦ ?_; subst hx
      have h2x : (2 : ℕ) • x = 0 := Subtype.ext <| Prod.ext (zmod2_two_nsmul x.1.1)
        (by change (2 : ℕ) • x.1.2 = 0; rw [(x.2.2 : x.1.2 = 0), smul_zero])
      have h2g : (2 : ℕ) • g x = 0 := by rw [← map_nsmul, h2x, map_zero]
      rw [nsmul_eq_mul] at h2g; rw [AddSubgroup.mem_bot]
      exact (mul_eq_zero.mp h2g).resolve_left (by norm_num)
    rw [heq] at hle; exact top_ne_bot (le_bot_iff.mp hle)
  exact ⟨isSISimple_int, hBisi, hBnot, hABisi, hfAB, hgBA,
    F, rfl, hFsi, hFb, hFt, hFuniq, haSoc_ne_F, haSoc_ne_top⟩

end DirectProducts

section TypeSetAndCorollaries

/-- Proposition 2.28 (`main.tex:569-570`): If $G$ is a non-homogeneous torsion-free ISI-group,
then $\tau(G) = \{t_1, t_2\}$ with $t_1 < t_2$, and the unique proper nonzero strongly invariant
subgroup of $G$ is $G(t_2)$. -/
theorem typeSet_eq_pair_of_isISI_of_not_isHomogeneous {G : Type*} [AddCommGroup G]
    [IsAddTorsionFree G] (hG : IsISI G) (hnh : ¬ IsHomogeneous G) :
    ∃ t₁ t₂ : BaerType, t₁ < t₂ ∧ typeSet G = {t₁, t₂} ∧
      IsStronglyInvariant (typeSubgroup G t₂) ∧
      typeSubgroup G t₂ ≠ ⊥ ∧ typeSubgroup G t₂ ≠ ⊤ := by
  classical
  have hnt : Nontrivial G := hG.1
  obtain ⟨a₀, b₀, ha₀, hb₀, hne_ab⟩ :
      ∃ a b : G, a ≠ 0 ∧ b ≠ 0 ∧ baerType G a ≠ baerType G b := by
    by_contra hno; push Not at hno; exact hnh ⟨hnt, ‹_›, hno⟩
  have hex_t₂ : ∃ t₂ ∈ typeSet G, typeSubgroup G t₂ ≠ ⊥ ∧ typeSubgroup G t₂ ≠ ⊤ := by
    by_contra hno; push Not at hno
    have hall_top : ∀ x : G, x ≠ 0 → typeSubgroup G (baerType G x) = ⊤ := fun x hx ↦
      hno (baerType G x) ⟨x, hx, rfl⟩ fun hbot ↦ hx <| by
        have hm : x ∈ typeSubgroup G (baerType G x) := (mem_typeSubgroup_iff G _ x).mpr le_rfl
        rwa [hbot, AddSubgroup.mem_bot] at hm
    have hab : baerType G a₀ ≤ baerType G b₀ :=
      (by rw [hall_top a₀ ha₀]; trivial : b₀ ∈ typeSubgroup G (baerType G a₀))
    have hba : baerType G b₀ ≤ baerType G a₀ :=
      (by rw [hall_top b₀ hb₀]; trivial : a₀ ∈ typeSubgroup G (baerType G b₀))
    exact hne_ab (le_antisymm hab hba)
  obtain ⟨t₂, ⟨y₀, hy₀, hy₀_type⟩, ht₂_bot, ht₂_top⟩ := hex_t₂
  let H := typeSubgroup G t₂
  have hHsi := isStronglyInvariant_typeSubgroup G t₂
  have hH_hom : ∀ x ∈ H, x ≠ 0 → baerType G x = t₂ := fun x hxH hx0 ↦ by
    let t' := baerType G x; let H' := typeSubgroup G t'
    have hH'bot : H' ≠ ⊥ := fun hbot ↦ hx0 <| by
      have hm : x ∈ H' := (mem_typeSubgroup_iff G t' x).mpr le_rfl
      rwa [hbot, AddSubgroup.mem_bot] at hm
    have hH'le : H' ≤ H := fun z (hz : t' ≤ baerType G z) ↦ le_trans (hxH : t₂ ≤ t') hz
    have hHeq := eq_of_isISI_of_proper hG (isStronglyInvariant_typeSubgroup G t')
      hH'bot (fun htop ↦ ht₂_top (eq_top_iff.mpr (htop ▸ hH'le))) hHsi ht₂_bot ht₂_top
    have hy_mem : y₀ ∈ H' := by
      change y₀ ∈ typeSubgroup G t'; rw [hHeq]
      exact (mem_typeSubgroup_iff G t₂ y₀).mpr (le_of_eq hy₀_type.symm)
    exact le_antisymm (hy₀_type ▸ (hy_mem : t' ≤ baerType G y₀)) hxH
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : G, x₁ ∉ H := by
    by_contra hno; push Not at hno; exact ht₂_top (eq_top_iff.mpr fun z _ ↦ hno z)
  have hx₁0 : x₁ ≠ 0 := fun h0 ↦ hx₁ (h0 ▸ H.zero_mem)
  let t₁ := baerType G x₁
  have ht₁_ne : t₁ ≠ t₂ := fun heq ↦ hx₁ ((mem_typeSubgroup_iff G t₂ x₁).mpr (le_of_eq heq.symm))
  have hclass : ∀ t ∈ typeSet G, t ≠ t₂ → t = t₁ ∧ t < t₂ := by
    intro t ⟨z, hz0, hz_type⟩ htne
    have hzbot : typeSubgroup G t ≠ ⊥ := fun hbot ↦ hz0 <| by
      have hm : z ∈ typeSubgroup G t := (mem_typeSubgroup_iff G t z).mpr (le_of_eq hz_type.symm)
      rwa [hbot, AddSubgroup.mem_bot] at hm
    have hztop : typeSubgroup G t = ⊤ := by
      by_contra hznt
      have hzeq := eq_of_isISI_of_proper hG (isStronglyInvariant_typeSubgroup G t)
        hzbot hznt hHsi ht₂_bot ht₂_top
      have hzH : z ∈ H := by
        change z ∈ typeSubgroup G t₂; rw [← hzeq]
        exact (mem_typeSubgroup_iff G t z).mpr (le_of_eq hz_type.symm)
      exact htne (hz_type.symm.trans (hH_hom z hzH hz0))
    have ht₁top : typeSubgroup G t₁ = ⊤ := by
      by_contra ht₁nt
      have ht₁eq := eq_of_isISI_of_proper hG (isStronglyInvariant_typeSubgroup G t₁)
        (fun hbot ↦ hx₁0 <| by
          have hm : x₁ ∈ typeSubgroup G t₁ := (mem_typeSubgroup_iff G t₁ x₁).mpr le_rfl
          rwa [hbot, AddSubgroup.mem_bot] at hm)
        ht₁nt hHsi ht₂_bot ht₂_top
      exact hx₁ <| by
        change x₁ ∈ typeSubgroup G t₂; rw [← ht₁eq]
        exact (mem_typeSubgroup_iff G t₁ x₁).mpr le_rfl
    have hle1 : t₁ ≤ t :=
      hz_type ▸ ((by rw [ht₁top]; trivial : z ∈ typeSubgroup G t₁) : t₁ ≤ baerType G z)
    have hle2 : t ≤ t₁ := (by rw [hztop]; trivial : x₁ ∈ typeSubgroup G t)
    exact ⟨le_antisymm hle2 hle1, lt_of_le_of_ne
      (hy₀_type ▸ ((by rw [hztop]; trivial : y₀ ∈ typeSubgroup G t) : t ≤ baerType G y₀)) htne⟩
  refine ⟨t₁, t₂, (hclass t₁ ⟨x₁, hx₁0, rfl⟩ ht₁_ne).2, ?_, hHsi, ht₂_bot, ht₂_top⟩
  ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ht ↦ if ht2 : t = t₂ then Or.inr ht2 else Or.inl (hclass t ht ht2).1,
    by rintro (rfl | rfl); exacts [⟨x₁, hx₁0, rfl⟩, ⟨y₀, hy₀, hy₀_type⟩]⟩

/-- Uniqueness addendum to Proposition 2.28 (`main.tex:569-570`): in a non-homogeneous
torsion-free ISI-group $G$ with $\tau(G) = \{t_1, t_2\}$ ($t_1 < t_2$), every proper nonzero
strongly invariant subgroup of $G$ equals $G(t_2)$. -/
theorem eq_typeSubgroup_of_isISI_of_not_isHomogeneous {G : Type*} [AddCommGroup G]
    [IsAddTorsionFree G] (hG : IsISI G) {t₂ : BaerType} (hbot : typeSubgroup G t₂ ≠ ⊥)
    (htop : typeSubgroup G t₂ ≠ ⊤) {H : AddSubgroup G} (hH : IsStronglyInvariant H)
    (hHb : H ≠ ⊥) (hHt : H ≠ ⊤) :
    H = typeSubgroup G t₂ :=
  eq_of_isISI_of_proper hG hH hHb hHt (isStronglyInvariant_typeSubgroup G t₂) hbot htop

/-- Note (`main.tex:576`): For a torsion-free ISI-group $G$ with a proper nonzero type subgroup
$H = G(t_2)$, $G(t_2)$ is s-irreducible. -/
theorem isStronglyIrreducible_typeSubgroup_of_isISI {G : Type*} [AddCommGroup G]
    [IsAddTorsionFree G] (hG : IsISI G) {t₂ : BaerType}
    (hbot : typeSubgroup G t₂ ≠ ⊥) (htop : typeSubgroup G t₂ ≠ ⊤) :
    IsStronglyIrreducible (typeSubgroup G t₂) := by
  let H := typeSubgroup G t₂
  have : Nontrivial H := nontrivial_of_ne_bot hbot
  have hHp := isPureSubgroup_typeSubgroup G t₂
  refine ⟨inferInstance, isAddTorsionFree_subtype H, fun F hFp hFsi ↦ ?_⟩
  by_cases hFb : F = ⊥
  · exact Or.inl hFb
  · right
    let FG : AddSubgroup G := F.map H.subtype; let K : AddSubgroup G := homSubgroup FG
    have hKb : K ≠ ⊥ := homSubgroup_ne_bot (mt (map_subtype_eq_bot_iff F).mp hFb)
    have hFGp : IsPureSubgroup FG := isPureSubgroup_map_of_isPureSubgroup hHp hFp
    have hK_le_H : K ≤ H := iSup_le fun φ _ ⟨u, hu⟩ ↦ hu ▸ by
      have hu_mem : (u : G) ∈ H := by
        rcases AddSubgroup.mem_map.mp u.2 with ⟨x, _, hxu⟩; exact hxu ▸ x.2
      exact le_trans (hu_mem : t₂ ≤ baerType G (u : G))
        ((baerType_subtype_eq_of_isPureSubgroup hFGp u) ▸ baerType_le_map φ u)
    have hKt : K ≠ ⊤ := fun htop' ↦ htop (eq_top_iff.mpr (htop' ▸ hK_le_H))
    have hKH := eq_of_isISI_of_proper hG (isStronglyInvariant_homSubgroup FG) hKb hKt
      (isStronglyInvariant_typeSubgroup G t₂) hbot htop
    have hK_le_FG : K ≤ FG := homSubgroup_map_le_of_le_self hFsi hK_le_H
    have hH_le_FG : H ≤ FG := by change typeSubgroup G t₂ ≤ FG; rw [← hKH]; exact hK_le_FG
    rw [eq_top_iff]; intro x _
    rcases AddSubgroup.mem_map.mp (hH_le_FG x.2) with ⟨y, hyF, hyx⟩
    exact Subtype.ext hyx ▸ hyF

/-- Corollary 2.29 (`main.tex:582-583`): If a torsion-free ISI-group $G$ has a proper nonzero
strongly invariant subgroup $H$ that is not $p$-pure for a prime $p$, then $G$ is homogeneous and
$pG \le F$ for every nonzero strongly invariant subgroup $F \le H$. -/
theorem isHomogeneous_and_nsmul_le_of_not_isPrimePure {G : Type*} [AddCommGroup G]
    [IsAddTorsionFree G] (hG : IsISI G) {H : AddSubgroup G} (hH : IsStronglyInvariant H)
    (hHb : H ≠ ⊥) (hHt : H ≠ ⊤) {p : ℕ} (hp : p.Prime) (hnpp : ¬ IsPrimePure p H) :
    IsHomogeneous G ∧ ∀ F : AddSubgroup H, IsStronglyInvariant F → F ≠ ⊥ →
      nsmulSubgroup G p ≤ F.map H.subtype := by
  have hpG_lt_H := nsmulSubgroup_lt_of_not_isPrimePure hG hH hHb hHt hp hnpp
  have hhom : IsHomogeneous G := by
    by_contra hnh
    obtain ⟨_, t₂, _, _, _, ht₂_bot, ht₂_top⟩ :=
      typeSet_eq_pair_of_isISI_of_not_isHomogeneous hG hnh
    have hHeq := eq_typeSubgroup_of_isISI_of_not_isHomogeneous hG ht₂_bot ht₂_top hH hHb hHt
    exact hnpp ((hHeq ▸ isPureSubgroup_typeSubgroup G t₂).isPrimePure hp)
  refine ⟨hhom, fun F hF hFb ↦ ?_⟩
  let FG : AddSubgroup G := F.map H.subtype; let K : AddSubgroup G := homSubgroup FG
  have hKb : K ≠ ⊥ := homSubgroup_ne_bot (mt (map_subtype_eq_bot_iff F).mp hFb)
  by_cases hKt : K = ⊤
  · exact nsmulSubgroup_le_map_of_homSubgroup_eq_top hpG_lt_H.le hF hKt
  · have hKH := eq_of_isISI_of_proper hG (isStronglyInvariant_homSubgroup FG) hKb hKt hH hHb hHt
    have hK_le_FG : K ≤ FG := homSubgroup_map_le_of_le_self hF hKH.le
    have hH_le_FG : H ≤ FG := hKH ▸ hK_le_FG
    exact le_trans hpG_lt_H.le hH_le_FG

end TypeSetAndCorollaries

end Papers.arxiv_2307_16224
