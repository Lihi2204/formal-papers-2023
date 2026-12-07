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

public import PaperLib.GroupTheory.Torsion.DivisibleStructure
public import PaperLib.GroupTheory.Torsion.Homocyclic
public import PaperLib.GroupTheory.Torsion.JannsenSaitoDivisible
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Papers.arxiv_2307_16224.BaerType

/-!
# Characterizations of ISI-Groups and Strongly ISI-Groups

This module formalizes the structural characterizations of ISI-groups and strongly ISI-groups
proved in Subsections 2.1 and 2.2 of Chekhlov and Danchev (`arXiv:2307.16224v1`):

- Uniqueness of the proper non-zero strongly invariant subgroup in any non-si-simple ISI-group
  (`isISI_iff_unique_proper_isStronglyInvariant`).
- Classification of torsion ISI-groups as elementary $p$-groups or $p^2$-bounded $p$-groups
  (`isISI_iff_of_isAddTorsion`).
- Equivalence of strongly ISI-groups, si-simple groups, and the hull condition
  $\mathrm{Hom}(F, G)F = G$ for all $F \ne 0$ (`isStronglyISI_iff_isSISimple`,
  `isStronglyISI_iff_forall_homSubgroup_eq_top`), together with the classification of torsion
  strongly ISI-groups as elementary $p$-groups (`isStronglyISI_iff_of_isAddTorsion`).

## Main declarations

- `isISI_iff_unique_proper_isStronglyInvariant`: Proposition 2.10 (`main.tex:334-335`).
- `isSISimple_of_prime_nsmul_eq_zero`, `isSISimple_of_isDivisible_of_isAddTorsionFree`:
  elementary $p$-groups and torsion-free divisible groups are si-simple.
- `isStronglyISI_iff_of_isAddTorsion`: classification of torsion strongly ISI-groups.
- `isISI_iff_of_isAddTorsion`: Theorem 2.11 (`main.tex:344-346`).
- `isStronglyISI_iff_forall_homSubgroup_eq_top`, `isStronglyISI_iff_isSISimple`,
  `isSISimple_iff_forall_homSubgroup_eq_top`: Lemma 2.32 (`main.tex:633-640`).

## Source correspondence

- `main.tex` (`arXiv:2307.16224v1`):
  - Subsection 2.1, Proposition 2.10 (`main.tex:334-335`):
    `isISI_iff_unique_proper_isStronglyInvariant`
  - Subsection 2.1, Theorem 2.11 (`main.tex:344-346`): `isISI_iff_of_isAddTorsion`
  - Subsection 2.2, Lemma 2.32 (`main.tex:633-640`): `isStronglyISI_iff_forall_homSubgroup_eq_top`,
    `isStronglyISI_iff_isSISimple`, `isSISimple_iff_forall_homSubgroup_eq_top`
  - Subsection 2.2 (torsion strongly ISI-groups): `isStronglyISI_iff_of_isAddTorsion`

## Formalization Notes

None.
-/

open scoped DirectSum Pointwise TensorProduct

public section

namespace Papers.arxiv_2307_16224

open PaperLib

section BasicCharacterizations

variable {G : Type*} [AddCommGroup G]

/-- Proposition 2.10 (`main.tex:334-335`): Let $G$ be a non-si-simple group (`Nontrivial G` and
`¬ IsSISimple G`). Then $G$ is an ISI-group if and only if $G$ has a unique proper non-zero
strongly invariant subgroup $H$. -/
theorem isISI_iff_unique_proper_isStronglyInvariant [Nontrivial G] (hnot : ¬ IsSISimple G) :
    IsISI G ↔ ∃! H : AddSubgroup G, IsStronglyInvariant H ∧ H ≠ ⊥ ∧ H ≠ ⊤ := by
  constructor
  · intro hISI
    have hex : ∃ H : AddSubgroup G, IsStronglyInvariant H ∧ H ≠ ⊥ ∧ H ≠ ⊤ := by
      by_contra hno
      push Not at hno
      refine hnot ⟨‹_›, fun S hS ↦ ?_⟩
      by_cases hSb : S = ⊥
      · exact Or.inl hSb
      · exact Or.inr (hno S hS hSb)
    rcases hex with ⟨H, hH, hHb, hHt⟩
    refine ⟨H, ⟨hH, hHb, hHt⟩, fun F ⟨hF, hFb, hFt⟩ ↦ ?_⟩
    have hHF : Nonempty (H ≃+ F) := hISI.2 H F hH hHb hHt hF hFb hFt
    have hFH : Nonempty (F ≃+ H) := hISI.2 F H hF hFb hFt hH hHb hHt
    exact le_antisymm (le_of_isStronglyInvariant_of_nonempty_addEquiv hH hHF)
      (le_of_isStronglyInvariant_of_nonempty_addEquiv hF hFH)
  · rintro ⟨H, _, huniq⟩
    refine ⟨‹_›, fun S₁ S₂ hS₁ h1b h1t hS₂ h2b h2t ↦ ?_⟩
    have h1 : S₁ = H := huniq S₁ ⟨hS₁, h1b, h1t⟩
    have h2 : S₂ = H := huniq S₂ ⟨hS₂, h2b, h2t⟩
    subst h1 h2
    exact ⟨AddEquiv.refl _⟩

/-- Lemma 2.32 (`main.tex:633-640`, equivalence `(a) ↔ (b)`): A group $G$ is a strongly ISI-group
if and only if $G$ is non-trivial and $\mathrm{Hom}(F, G)F = G$ holds for every non-zero subgroup
$F \le G$. -/
theorem isStronglyISI_iff_forall_homSubgroup_eq_top :
    IsStronglyISI G ↔ Nontrivial G ∧ ∀ F : AddSubgroup G, F ≠ ⊥ → homSubgroup F = ⊤ := by
  constructor
  · intro hSISI
    have : Nontrivial G := hSISI.1
    refine ⟨hSISI.1, fun F hFb ↦ ?_⟩
    have hsi : IsStronglyInvariant (homSubgroup F) := isStronglyInvariant_homSubgroup F
    have hne : homSubgroup F ≠ ⊥ := homSubgroup_ne_bot hFb
    have heq : Nonempty ((homSubgroup F) ≃+ (⊤ : AddSubgroup G)) :=
      hSISI.2 (homSubgroup F) ⊤ hsi hne isStronglyInvariant_top
        (top_ne_bot : (⊤ : AddSubgroup G) ≠ ⊥)
    obtain ⟨e⟩ := heq
    exact eq_top_of_isStronglyInvariant_of_nonempty_addEquiv hsi ⟨e.trans AddSubgroup.topEquiv⟩
  · rintro ⟨hnt, hhom⟩
    refine ⟨hnt, fun S₁ S₂ hS₁ h1b hS₂ h2b ↦ ?_⟩
    have h1 : S₁ = ⊤ :=
      (isStronglyInvariant_iff_homSubgroup_eq S₁).mp hS₁ ▸ hhom S₁ h1b
    have h2 : S₂ = ⊤ :=
      (isStronglyInvariant_iff_homSubgroup_eq S₂).mp hS₂ ▸ hhom S₂ h2b
    subst h1 h2
    exact ⟨AddEquiv.refl _⟩

/-- Lemma 2.32 (`main.tex:633-640`, equivalence `(a) ↔ (c)`): A group $G$ is a strongly ISI-group
if and only if $G$ is si-simple. -/
theorem isStronglyISI_iff_isSISimple :
    IsStronglyISI G ↔ IsSISimple G := by
  refine ⟨fun hSISI ↦ ⟨hSISI.1, fun S hS ↦ ?_⟩, IsSISimple.isStronglyISI⟩
  by_cases hSb : S = ⊥
  · exact Or.inl hSb
  · right
    have hhom := ((isStronglyISI_iff_forall_homSubgroup_eq_top).mp hSISI).2 S hSb
    rwa [(isStronglyInvariant_iff_homSubgroup_eq S).mp hS] at hhom

/-- Lemma 2.32 (`main.tex:633-640`, equivalence `(b) ↔ (c)`): A group $G$ is si-simple if and only
if $G$ is non-trivial and $\mathrm{Hom}(F, G)F = G$ for every non-zero subgroup $F \le G$. -/
theorem isSISimple_iff_forall_homSubgroup_eq_top :
    IsSISimple G ↔ Nontrivial G ∧ ∀ F : AddSubgroup G, F ≠ ⊥ → homSubgroup F = ⊤ :=
  isStronglyISI_iff_isSISimple.symm.trans isStronglyISI_iff_forall_homSubgroup_eq_top

end BasicCharacterizations

section TorsionAndElementary

/-- Every non-zero elementary $p$-group is si-simple. -/
theorem isSISimple_of_prime_nsmul_eq_zero {G : Type*} [AddCommGroup G] [Nontrivial G]
    {p : ℕ} (hp : p.Prime) (hpG : ∀ x : G, p • x = 0) :
    IsSISimple G := by
  have : Fact p.Prime := ⟨hp⟩
  have : Module (ZMod p) G := AddCommGroup.zmodModule hpG
  rw [isSISimple_iff_forall_homSubgroup_eq_top]
  refine ⟨inferInstance, fun F hFb ↦ ?_⟩
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, hxF, hx0⟩ : ∃ x ∈ F, x ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hFb (eq_bot_iff.mpr fun z hz ↦ hno z hz)
  have hli : LinearIndepOn (ZMod p) id ({x} : Set G) := by
    rw [linearIndepOn_iff]
    intro l hl hl0
    rw [Finsupp.mem_supported] at hl
    ext z
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    by_cases hzx : z = x
    · subst hzx
      by_contra hlx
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
        rw [smul_zero, smul_smul, inv_mul_cancel₀ hlx, one_smul] at this
        exact this
      exact hx0 h0
    · exact Classical.not_not.mp fun hnz ↦
        hzx (Set.mem_singleton_iff.mp (hl (Finsupp.mem_support_iff.mpr hnz)))
  let b := Module.Basis.extend hli
  let φlin : G →ₗ[ZMod p] G := b.constr (ZMod p) (fun _ ↦ y)
  let ψ : F →+ G := φlin.toAddMonoidHom.comp F.subtype
  have hψx : ψ ⟨x, hxF⟩ = y := by
    change φlin.toAddMonoidHom x = y
    let xelt : hli.extend (Set.subset_univ ({x} : Set G)) :=
      ⟨x, hli.subset_extend (Set.subset_univ _) (Set.mem_singleton x)⟩
    have hx_b : x = b xelt :=
      (Module.Basis.extend_apply_self hli xelt).symm
    rw [hx_b]
    exact Module.Basis.constr_basis b (ZMod p) (fun _ ↦ y) xelt
  exact AddSubgroup.mem_iSup_of_mem ψ ⟨⟨x, hxF⟩, hψx⟩

/-- Every non-zero torsion-free divisible group is fi-simple and hence si-simple. -/
theorem isSISimple_of_isDivisible_of_isAddTorsionFree {D : Type*} [AddCommGroup D] [Nontrivial D]
    [AddCommGroup.IsDivisible D] [IsAddTorsionFree D] :
    IsSISimple D := by
  let : Module ℚ D := AddCommGroup.ratModuleOfIsDivisibleTorsionFree D
  rw [isSISimple_iff_forall_homSubgroup_eq_top]
  refine ⟨inferInstance, fun F hFb ↦ ?_⟩
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, hxF, hx0⟩ : ∃ x ∈ F, x ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hFb (eq_bot_iff.mpr fun z hz ↦ hno z hz)
  have hli : LinearIndepOn ℚ id ({x} : Set D) :=
    (linearIndepOn_singleton_iff (R := ℚ) (M := D)).mpr hx0
  let b := Module.Basis.extend hli
  let φlin : D →ₗ[ℚ] D := b.constr ℚ (fun _ ↦ y)
  let ψ : F →+ D := φlin.toAddMonoidHom.comp F.subtype
  have hψx : ψ ⟨x, hxF⟩ = y := by
    change φlin.toAddMonoidHom x = y
    let xelt : hli.extend (Set.subset_univ ({x} : Set D)) :=
      ⟨x, hli.subset_extend (Set.subset_univ _) (Set.mem_singleton x)⟩
    have hx_b : x = Module.Basis.extend hli xelt :=
      (Module.Basis.extend_apply_self hli xelt).symm
    rw [hx_b]
    exact Module.Basis.constr_basis b ℚ (fun _ ↦ y) xelt
  exact AddSubgroup.mem_iSup_of_mem ψ ⟨⟨x, hxF⟩, hψx⟩

/-- Subsection 2.2: A non-zero torsion group is a strongly ISI-group if and only if it is a
non-zero elementary $p$-group for some prime $p$. -/
theorem isStronglyISI_iff_of_isAddTorsion {G : Type*} [AddCommGroup G] (htor : IsAddTorsion G) :
    IsStronglyISI G ↔ ∃ p : ℕ, p.Prime ∧ Nontrivial G ∧ ∀ x : G, p • x = 0 := by
  constructor
  · intro hSISI
    have : Nontrivial G := hSISI.1
    have hsis : IsSISimple G := isStronglyISI_iff_isSISimple.mp hSISI
    obtain ⟨g, hg0⟩ := exists_ne (0 : G)
    have hord_pos : 0 < addOrderOf g := (htor g).addOrderOf_pos
    have hord_ne1 : addOrderOf g ≠ 1 := by
      intro h1
      have h1g : 1 • g = 0 := h1 ▸ addOrderOf_nsmul_eq_zero g
      exact hg0 (by simpa using h1g)
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hord_ne1
    rcases hpdvd with ⟨k, hk⟩
    have hk_lt : k < addOrderOf g := by
      have hk_pos : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hord_pos)
      calc k = 1 * k := (one_mul k).symm
        _ < p * k := Nat.mul_lt_mul_of_pos_right hp.one_lt hk_pos
        _ = addOrderOf g := hk.symm
    have hkg0 : k • g ≠ 0 := fun h0 ↦
      Nat.not_lt_of_ge (addOrderOf_le_of_nsmul_eq_zero (Nat.pos_of_mul_pos_left (hk ▸ hord_pos)) h0)
        hk_lt
    have hpkg : p • (k • g) = 0 := by
      rw [← mul_nsmul', ← hk, addOrderOf_nsmul_eq_zero]
    have hsoc_ne : AddCommGroup.pSocle G p ≠ ⊥ := by
      intro hbot
      have hmem : k • g ∈ AddCommGroup.pSocle G p := hpkg
      rw [hbot, AddSubgroup.mem_bot] at hmem
      exact hkg0 hmem
    have hsoc_si : IsStronglyInvariant (AddCommGroup.pSocle G p) := by
      rw [isStronglyInvariant_iff]
      intro ψ ⟨x, hx⟩
      have hx' : p • (⟨x, hx⟩ : AddCommGroup.pSocle G p) = 0 := Subtype.ext hx
      change p • ψ ⟨x, hx⟩ = 0
      rw [← map_nsmul, hx', map_zero]
    have hsoc_top : AddCommGroup.pSocle G p = ⊤ := by
      rcases hsis.2 (AddCommGroup.pSocle G p) hsoc_si with h | h
      · exact absurd h hsoc_ne
      · exact h
    refine ⟨p, hp, inferInstance, fun x ↦ ?_⟩
    have hx : x ∈ AddCommGroup.pSocle G p := by rw [hsoc_top]; trivial
    exact hx
  · rintro ⟨p, hp, hnt, hpG⟩
    have : Nontrivial G := hnt
    exact (isSISimple_of_prime_nsmul_eq_zero hp hpG).isStronglyISI

/-- Helper: in a $p^2$-bounded group $G$, any element $u$ with $p \cdot u \ne 0$ generates a
direct summand of $G$ isomorphic to $\mathbb{Z}/p^2\mathbb{Z}$. -/
private lemma exists_retract_of_nsmul_ne_zero_of_sq_eq_zero {G : Type*} [AddCommGroup G]
    {p : ℕ} (hp : p.Prime) (hp2G : ∀ x : G, p ^ 2 • x = 0) {u : G} (hpu : p • u ≠ 0) :
    ∃ r : G →+ ZMod (p ^ 2), r u = 1 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let f : ZMod (p ^ 2) →+ G := AddCommGroup.zmodEvalHom hp2G u
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hval : a.val • u = 0 := by
      simpa [f, AddCommGroup.zmodEvalHom_eq_val_nsmul] using ha
    have hdvd : addOrderOf u ∣ a.val := addOrderOf_dvd_of_nsmul_eq_zero hval
    have hord_dvd : addOrderOf u ∣ p ^ 2 := addOrderOf_dvd_of_nsmul_eq_zero (hp2G u)
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hord_dvd
    have hk2 : k = 2 := by
      interval_cases k
      · have h1u : addOrderOf u • u = 0 := addOrderOf_nsmul_eq_zero u
        rw [hk_eq, pow_zero, one_nsmul] at h1u
        exact absurd h1u fun h0 ↦ hpu (by rw [h0, smul_zero])
      · rw [pow_one] at hk_eq
        have : p • u = 0 := hk_eq ▸ addOrderOf_nsmul_eq_zero u
        exact absurd this hpu
      · rfl
    rw [hk2] at hk_eq
    rw [hk_eq] at hdvd
    exact (ZMod.natCast_zmod_val a).symm.trans ((ZMod.natCast_eq_zero_iff a.val (p ^ 2)).mpr hdvd)
  let : Module (ZMod (p ^ 2)) G := AddCommGroup.zmodModule hp2G
  let flin : ZMod (p ^ 2) →ₗ[ZMod (p ^ 2)] G := AddCommGroup.zmodEvalLinearMap hp2G u
  have hbaer : Module.Baer (ZMod (p ^ 2)) (ZMod (p ^ 2)) := by
    intro I g
    by_cases hunit : ∃ x ∈ I, IsUnit x
    · rcases hunit with ⟨x, hxI, ux, hux⟩
      have h1I : (1 : ZMod (p ^ 2)) ∈ I := by
        simpa [← hux, mul_comm] using I.smul_mem (ux⁻¹ : (ZMod (p ^ 2))ˣ) hxI
      refine ⟨LinearMap.mulRight (ZMod (p ^ 2)) (g ⟨1, h1I⟩), fun y hyI ↦ ?_⟩
      change y * g ⟨1, h1I⟩ = g ⟨y, hyI⟩
      have hy_eq : (⟨y, hyI⟩ : I) = y • (⟨1, h1I⟩ : I) := Subtype.ext (mul_one y).symm
      rw [hy_eq, map_smul, smul_eq_mul]
    · push Not at hunit
      have hdvd_p : ∀ x ∈ I, p ∣ x.val := by
        intro x hxI
        by_contra hndvd
        have hcop : Nat.Coprime x.val (p ^ 2) :=
          Nat.Coprime.pow_right 2 (hp.coprime_iff_not_dvd.mpr hndvd).symm
        exact hunit x hxI ((ZMod.isUnit_iff_coprime x.val (p ^ 2)).mpr hcop |> fun h ↦ by
          simpa [ZMod.natCast_zmod_val] using h)
      by_cases hIbot : I = ⊥
      · refine ⟨0, fun y hyI ↦ ?_⟩
        rw [hIbot, Submodule.mem_bot] at hyI
        subst hyI
        exact (map_zero g).symm
      · obtain ⟨x₀, hx₀I, hx₀_ne⟩ : ∃ x₀ ∈ I, x₀ ≠ 0 := by
          by_contra hno; push Not at hno
          exact hIbot (eq_bot_iff.mpr fun z hz ↦ hno z hz)
        rcases hdvd_p x₀ hx₀I with ⟨c, hc⟩
        have hc_lt : c < p := by
          have hx₀_lt : x₀.val < p ^ 2 := ZMod.val_lt x₀
          rw [hc, sq] at hx₀_lt
          exact Nat.lt_of_mul_lt_mul_left hx₀_lt
        have hc_pos : 0 < c := by
          by_contra hc0
          simp only [not_lt, Nat.le_zero] at hc0
          rw [hc0, mul_zero] at hc
          exact hx₀_ne (ZMod.val_injective (p ^ 2) (hc.trans ZMod.val_zero.symm))
        have hc_ndvd : ¬ p ∣ c := Nat.not_dvd_of_pos_of_lt hc_pos hc_lt
        have hc_unit : IsUnit (c : ZMod (p ^ 2)) := by
          have hcop : Nat.Coprime c (p ^ 2) :=
            Nat.Coprime.pow_right 2 (hp.coprime_iff_not_dvd.mpr hc_ndvd).symm
          exact (ZMod.isUnit_iff_coprime c (p ^ 2)).mpr hcop
        rcases hc_unit with ⟨uc, huc⟩
        have hx₀_eq : x₀ = (uc : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
          apply ZMod.val_injective (p ^ 2)
          rw [hc, mul_comm, huc]
          have hpc_lt : c * p < p ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hc_lt hp.pos
          simpa [Nat.cast_mul] using (ZMod.val_natCast_of_lt hpc_lt).symm
        have hpI : (p : ZMod (p ^ 2)) ∈ I := by
          have hmem' : (uc⁻¹ : (ZMod (p ^ 2))ˣ) • x₀ ∈ I := I.smul_mem _ hx₀I
          have heq' : (uc⁻¹ : (ZMod (p ^ 2))ˣ) • x₀ = (p : ZMod (p ^ 2)) := by
            rw [hx₀_eq, Units.smul_def, smul_eq_mul, ← mul_assoc, Units.inv_mul, one_mul]
          rwa [heq'] at hmem'
        have hpg0 : p • g ⟨p, hpI⟩ = 0 := by
          rw [← map_nsmul]
          have hp2I : p • (⟨p, hpI⟩ : I) = 0 := by
            ext
            change p • (p : ZMod (p ^ 2)) = 0
            rw [nsmul_eq_mul, ← Nat.cast_mul, ← sq, ZMod.natCast_self]
          rw [hp2I, map_zero]
        have hpdvd_g : p ∣ (g ⟨p, hpI⟩).val := by
          have hval0 : (p • g ⟨p, hpI⟩).val = 0 := by rw [hpg0, ZMod.val_zero]
          have hp_lt : p < p ^ 2 := by
            calc p = p * 1 := (mul_one p).symm
              _ < p * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
              _ = p ^ 2 := (sq p).symm
          rw [nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast_of_lt hp_lt] at hval0
          have hp2dvd : p ^ 2 ∣ p * (g ⟨p, hpI⟩).val := Nat.dvd_of_mod_eq_zero hval0
          exact Nat.dvd_of_mul_dvd_mul_left hp.pos ((sq p) ▸ hp2dvd)
        rcases hpdvd_g with ⟨d, hd⟩
        have hg_eq : g ⟨p, hpI⟩ = (p : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) := by
          apply ZMod.val_injective (p ^ 2)
          rw [hd]
          have hpd_lt : p * d < p ^ 2 := by
            rw [← hd]; exact ZMod.val_lt _
          simpa [Nat.cast_mul] using (ZMod.val_natCast_of_lt hpd_lt).symm
        refine ⟨LinearMap.mulRight (ZMod (p ^ 2)) (d : ZMod (p ^ 2)), fun y hyI ↦ ?_⟩
        rcases hdvd_p y hyI with ⟨k, hk⟩
        have hy_eq : (⟨y, hyI⟩ : I) = k • (⟨p, hpI⟩ : I) := by
          ext
          change y = k • (p : ZMod (p ^ 2))
          apply ZMod.val_injective (p ^ 2)
          rw [hk, nsmul_eq_mul, ← Nat.cast_mul, mul_comm p k]
          have hkp_lt : k * p < p ^ 2 := by rw [mul_comm, ← hk]; exact ZMod.val_lt y
          simpa [Nat.cast_mul] using (ZMod.val_natCast_of_lt hkp_lt).symm
        have hy_val_eq : y = k • (p : ZMod (p ^ 2)) := congrArg Subtype.val hy_eq
        change y * (d : ZMod (p ^ 2)) = g ⟨y, hyI⟩
        rw [hy_eq, map_nsmul, hg_eq, hy_val_eq, nsmul_eq_mul, nsmul_eq_mul, mul_assoc]
  obtain ⟨rlin, hrlin⟩ := hbaer.extension_property flin hfinj LinearMap.id
  refine ⟨rlin.toAddMonoidHom, ?_⟩
  have h1 : rlin.toAddMonoidHom (flin.toAddMonoidHom 1) = 1 := DFunLike.congr_fun hrlin 1
  have hflin1 : flin.toAddMonoidHom 1 = u := AddCommGroup.zmodEvalHom_one hp2G u
  rwa [hflin1] at h1

/-- Theorem 2.11 (`main.tex:344-346`): A non-zero torsion group $G$ is an ISI-group if and only
if for some prime $p$, either $pG = \{0\}$ or $p^2G = \{0\}$. -/
theorem isISI_iff_of_isAddTorsion {G : Type*} [AddCommGroup G] (htor : IsAddTorsion G) :
    IsISI G ↔ ∃ p : ℕ, p.Prime ∧ Nontrivial G ∧
      ((∀ x : G, p • x = 0) ∨ (∀ x : G, p ^ 2 • x = 0)) := by
  constructor
  · intro hISI
    have : Nontrivial G := hISI.1
    obtain ⟨g, hg0⟩ := exists_ne (0 : G)
    have hord_pos : 0 < addOrderOf g := (htor g).addOrderOf_pos
    have hord_ne1 : addOrderOf g ≠ 1 := by
      intro h1
      have h1g : 1 • g = 0 := h1 ▸ addOrderOf_nsmul_eq_zero g
      exact hg0 (by simpa using h1g)
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hord_ne1
    rcases hpdvd with ⟨k, hk⟩
    have hk_lt : k < addOrderOf g := by
      have hk_pos : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hord_pos)
      calc k = 1 * k := (one_mul k).symm
        _ < p * k := Nat.mul_lt_mul_of_pos_right hp.one_lt hk_pos
        _ = addOrderOf g := hk.symm
    have hkg0 : k • g ≠ 0 := fun h0 ↦
      Nat.not_lt_of_ge (addOrderOf_le_of_nsmul_eq_zero (Nat.pos_of_mul_pos_left (hk ▸ hord_pos)) h0)
        hk_lt
    have hpkg : p • (k • g) = 0 := by
      rw [← mul_nsmul', ← hk, addOrderOf_nsmul_eq_zero]
    have hsoc1_ne : AddCommGroup.pSocle G p ≠ ⊥ := by
      intro hbot
      have hmem : k • g ∈ AddCommGroup.pSocle G p := hpkg
      rw [hbot, AddSubgroup.mem_bot] at hmem
      exact hkg0 hmem
    refine ⟨p, hp, inferInstance, ?_⟩
    by_cases h1 : AddCommGroup.pSocle G p = ⊤
    · left
      intro x
      have hx : x ∈ AddCommGroup.pSocle G p := by rw [h1]; trivial
      exact hx
    · right
      have hsoc_le_pcomp : AddCommGroup.pSocle G p ≤ AddCommGroup.primaryComponent G p :=
        fun x hx ↦ ⟨1, by simpa using hx⟩
      have hpcomp_ne_bot : AddCommGroup.primaryComponent G p ≠ ⊥ :=
        fun hbot ↦ hsoc1_ne (eq_bot_iff.mpr (hbot ▸ hsoc_le_pcomp))
      have hpcomp_top : AddCommGroup.primaryComponent G p = ⊤ := by
        by_contra hpcomp_ne_top
        have hptp_ne_bot : AddCommGroup.primeToPTorsion G p ≠ ⊥ := by
          intro hbot
          apply hpcomp_ne_top
          rw [eq_top_iff]
          intro x _
          let e := AddCommGroup.torsionEquivPrimaryProdPrimeToP G (Or.inr hp)
          let ab := e (⟨x, htor x⟩ : AddCommGroup.torsion G)
          have hb0 : ab.2 = 0 := by
            ext
            exact AddSubgroup.mem_bot.mp (hbot ▸ ab.2.2)
          have hax : (ab.1 : G) = x := by
            have hsymm : e.symm ab = ⟨x, htor x⟩ := e.symm_apply_apply _
            have hval : (ab.1 : G) + (ab.2 : G) = x := congrArg Subtype.val hsymm
            rw [hb0] at hval
            simpa only [ZeroMemClass.coe_zero, add_zero] using hval
          exact hax ▸ ab.1.2
        have hptp_ne_top : AddCommGroup.primeToPTorsion G p ≠ ⊤ := by
          intro htop
          have hmem : k • g ∈ AddCommGroup.primeToPTorsion G p := by rw [htop]; trivial
          rcases (AddCommGroup.mem_primeToPTorsion_iff_exists_nsmul_eq_zero
            (p := p) (g := k • g)).mp hmem with ⟨m, _, hcop, hmkg⟩
          have hbez := Nat.gcd_eq_gcd_ab p m
          rw [hcop.symm.gcd_eq_one] at hbez
          have hpz : (p : ℤ) • (k • g) = 0 := by rw [natCast_zsmul]; exact hpkg
          have hmz : (m : ℤ) • (k • g) = 0 := by rw [natCast_zsmul]; exact hmkg
          have hcomb : ((1 : ℕ) : ℤ) • (k • g) =
              ((p : ℤ) * Nat.gcdA p m + (m : ℤ) * Nat.gcdB p m) • (k • g) := by
            congr 1
          rw [add_smul, mul_smul, mul_smul, smul_comm (p : ℤ), smul_comm (m : ℤ),
            hpz, hmz, smul_zero, smul_zero, add_zero] at hcomb
          exact hkg0 (by simpa [natCast_zsmul] using hcomb)
        have heq_ptp : AddCommGroup.primaryComponent G p = AddCommGroup.primeToPTorsion G p := by
          have hpcomp_si : IsStronglyInvariant (AddCommGroup.primaryComponent G p) := by
            rw [isStronglyInvariant_iff]
            intro ψ ⟨x, hx⟩
            rcases hx with ⟨n, hn⟩
            refine ⟨n, ?_⟩
            rw [← map_nsmul]
            have hn' : p ^ n • (⟨x, ⟨n, hn⟩⟩ : AddCommGroup.primaryComponent G p) = 0 :=
              Subtype.ext hn
            rw [hn', map_zero]
          have hptp_si : IsStronglyInvariant (AddCommGroup.primeToPTorsion G p) := by
            rw [isStronglyInvariant_iff]
            intro ψ ⟨x, hx⟩
            rcases (AddCommGroup.mem_primeToPTorsion_iff_exists_nsmul_eq_zero
              (p := p) (g := x)).mp hx with ⟨m, hm_pos, hcop, hmx⟩
            refine (AddCommGroup.mem_primeToPTorsion_iff_exists_nsmul_eq_zero
              (p := p) (g := ψ ⟨x, hx⟩)).mpr ⟨m, hm_pos, hcop, ?_⟩
            rw [← map_nsmul]
            have hm_sub : m • (⟨x, hx⟩ : AddCommGroup.primeToPTorsion G p) = 0 := Subtype.ext hmx
            rw [hm_sub, map_zero]
          have heq1 := hISI.2 (AddCommGroup.primaryComponent G p) (AddCommGroup.primeToPTorsion G p)
            hpcomp_si hpcomp_ne_bot hpcomp_ne_top hptp_si hptp_ne_bot hptp_ne_top
          have heq2 := hISI.2 (AddCommGroup.primeToPTorsion G p) (AddCommGroup.primaryComponent G p)
            hptp_si hptp_ne_bot hptp_ne_top hpcomp_si hpcomp_ne_bot hpcomp_ne_top
          exact le_antisymm
            (le_of_isStronglyInvariant_of_nonempty_addEquiv hptp_si heq2)
            (le_of_isStronglyInvariant_of_nonempty_addEquiv hpcomp_si heq1)
        have hmem_both : k • g ∈ AddCommGroup.primeToPTorsion G p :=
          heq_ptp ▸ (hsoc_le_pcomp hpkg)
        rcases (AddCommGroup.mem_primeToPTorsion_iff_exists_nsmul_eq_zero
          (p := p) (g := k • g)).mp hmem_both with ⟨m, _, hcop, hmkg⟩
        have hbez := Nat.gcd_eq_gcd_ab p m
        rw [hcop.symm.gcd_eq_one] at hbez
        have hpz : (p : ℤ) • (k • g) = 0 := by rw [natCast_zsmul]; exact hpkg
        have hmz : (m : ℤ) • (k • g) = 0 := by rw [natCast_zsmul]; exact hmkg
        have hcomb : ((1 : ℕ) : ℤ) • (k • g) =
            ((p : ℤ) * Nat.gcdA p m + (m : ℤ) * Nat.gcdB p m) • (k • g) := by
          congr 1
        rw [add_smul, mul_smul, mul_smul, smul_comm (p : ℤ), smul_comm (m : ℤ),
          hpz, hmz, smul_zero, smul_zero, add_zero] at hcomb
        exact hkg0 (by simpa [natCast_zsmul] using hcomb)
      have hsoc2_top : nsmulKerSubgroup G (p ^ 2) = ⊤ := by
        by_contra hsoc2_ne_top
        have hsoc1_le_2 : AddCommGroup.pSocle G p ≤ nsmulKerSubgroup G (p ^ 2) := by
          intro x hx
          have hx' : p • x = 0 := hx
          rw [mem_nsmulKerSubgroup_iff, sq, mul_nsmul', hx', smul_zero]
        have hsoc2_ne_bot : nsmulKerSubgroup G (p ^ 2) ≠ ⊥ :=
          fun hbot ↦ hsoc1_ne (eq_bot_iff.mpr (hbot ▸ hsoc1_le_2))
        have hsoc1_si : IsStronglyInvariant (AddCommGroup.pSocle G p) := by
          rw [isStronglyInvariant_iff]
          intro ψ ⟨x, hx⟩
          have hx' : p • (⟨x, hx⟩ : AddCommGroup.pSocle G p) = 0 := Subtype.ext hx
          change p • ψ ⟨x, hx⟩ = 0
          rw [← map_nsmul, hx', map_zero]
        have hsoc2_si : IsStronglyInvariant (nsmulKerSubgroup G (p ^ 2)) := by
          rw [isStronglyInvariant_iff]
          intro ψ ⟨x, hx⟩
          have hx' : p ^ 2 • (⟨x, hx⟩ : nsmulKerSubgroup G (p ^ 2)) = 0 := Subtype.ext hx
          change p ^ 2 • ψ ⟨x, hx⟩ = 0
          rw [← map_nsmul, hx', map_zero]
        have heq12 : AddCommGroup.pSocle G p = nsmulKerSubgroup G (p ^ 2) := by
          have heq1 := hISI.2 (AddCommGroup.pSocle G p) (nsmulKerSubgroup G (p ^ 2))
            hsoc1_si hsoc1_ne h1 hsoc2_si hsoc2_ne_bot hsoc2_ne_top
          have heq2 := hISI.2 (nsmulKerSubgroup G (p ^ 2)) (AddCommGroup.pSocle G p)
            hsoc2_si hsoc2_ne_bot hsoc2_ne_top hsoc1_si hsoc1_ne h1
          exact le_antisymm
            (le_of_isStronglyInvariant_of_nonempty_addEquiv hsoc2_si heq2)
            (le_of_isStronglyInvariant_of_nonempty_addEquiv hsoc1_si heq1)
        apply h1
        rw [eq_top_iff]
        intro x _
        have hx_p : x ∈ AddCommGroup.primaryComponent G p := by rw [hpcomp_top]; trivial
        rcases hx_p with ⟨n, hn⟩
        induction n with
        | zero =>
          simp only [pow_zero, one_nsmul] at hn
          change p • x = 0
          rw [hn, smul_zero]
        | succ n ih =>
          rcases n with _ | n
          · simpa using hn
          · have hmem2 : (p ^ n) • x ∈ nsmulKerSubgroup G (p ^ 2) := by
              rw [mem_nsmulKerSubgroup_iff, ← mul_nsmul', ← pow_add]
              simpa [Nat.add_comm 2 n] using hn
            rw [← heq12] at hmem2
            have hmem1 : (p ^ (n + 1)) • x = 0 := by
              rw [pow_succ', mul_nsmul']
              exact hmem2
            exact ih hmem1
      intro x
      have hx : x ∈ nsmulKerSubgroup G (p ^ 2) := by rw [hsoc2_top]; trivial
      exact hx
  · rintro ⟨p, hp, hnt, hpG | hp2G⟩
    · have : Nontrivial G := hnt
      exact (isSISimple_of_prime_nsmul_eq_zero hp hpG).isISI
    · have : Nontrivial G := hnt
      by_cases hpG : ∀ x : G, p • x = 0
      · exact (isSISimple_of_prime_nsmul_eq_zero hp hpG).isISI
      · push Not at hpG
        obtain ⟨x₀, hx₀⟩ := hpG
        have hsoc_ne_bot : AddCommGroup.pSocle G p ≠ ⊥ := by
          intro hbot
          have hmem : p • x₀ ∈ AddCommGroup.pSocle G p := by
            change p • (p • x₀) = 0
            rw [← mul_nsmul', ← sq]
            exact hp2G x₀
          rw [hbot, AddSubgroup.mem_bot] at hmem
          exact hx₀ hmem
        have hsoc_ne_top : AddCommGroup.pSocle G p ≠ ⊤ := by
          intro htop
          have hmem : x₀ ∈ AddCommGroup.pSocle G p := by rw [htop]; trivial
          exact hx₀ hmem
        have huniq : ∀ S : AddSubgroup G, IsStronglyInvariant S → S ≠ ⊥ → S ≠ ⊤ →
            S = AddCommGroup.pSocle G p := by
          intro S hS hSb hSt
          by_cases hle : S ≤ AddCommGroup.pSocle G p
          · have : Nontrivial (AddCommGroup.pSocle G p) := by
              obtain ⟨z, hz, hz0⟩ : ∃ z ∈ AddCommGroup.pSocle G p, z ≠ 0 := by
                by_contra hno; push Not at hno
                exact hsoc_ne_bot (eq_bot_iff.mpr fun z hz ↦ hno z hz)
              exact ⟨⟨0, ⟨z, hz⟩, fun h0 ↦ hz0 (congrArg Subtype.val h0).symm⟩⟩
            have hsoc_elemp : ∀ y : AddCommGroup.pSocle G p, p • y = 0 := by
              intro y; ext; exact y.2
            have hsoc_sis : IsSISimple (AddCommGroup.pSocle G p) :=
              isSISimple_of_prime_nsmul_eq_zero hp hsoc_elemp
            let S' : AddSubgroup (AddCommGroup.pSocle G p) :=
              AddSubgroup.comap (AddCommGroup.pSocle G p).subtype S
            have hS'_si : IsStronglyInvariant S' := by
              rw [isStronglyInvariant_iff]
              intro ψ ⟨y, hy⟩
              let eS : S ≃+ S' :=
                { toFun := fun s ↦ ⟨⟨s.1, hle s.2⟩, s.2⟩
                  invFun := fun z ↦ ⟨z.1.1, z.2⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl
                  map_add' := fun _ _ ↦ rfl }
              let ψ' : S →+ G :=
                (AddCommGroup.pSocle G p).subtype.comp (ψ.comp eS.toAddMonoidHom)
              exact (isStronglyInvariant_iff S).mp hS ψ' ⟨y.1, hy⟩
            have hS'_ne_bot : S' ≠ ⊥ := by
              intro hbot
              apply hSb
              rw [eq_bot_iff]
              intro s hs
              have hmem : (⟨s, hle hs⟩ : AddCommGroup.pSocle G p) ∈ S' := hs
              rw [hbot, AddSubgroup.mem_bot] at hmem
              exact congrArg Subtype.val hmem
            rcases hsoc_sis.2 S' hS'_si with h | h
            · exact absurd h hS'_ne_bot
            · refine le_antisymm hle fun z hz ↦ ?_
              have hmem : (⟨z, hz⟩ : AddCommGroup.pSocle G p) ∈ S' := by rw [h]; trivial
              exact hmem
          · exfalso
            obtain ⟨u, huS, hu_not_soc⟩ : ∃ u ∈ S, u ∉ AddCommGroup.pSocle G p := by
              by_contra hno
              push Not at hno
              exact hle hno
            obtain ⟨r, hr⟩ := exists_retract_of_nsmul_ne_zero_of_sq_eq_zero hp hp2G hu_not_soc
            apply hSt
            rw [eq_top_iff]
            intro y _
            have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
            let fy : ZMod (p ^ 2) →+ G := AddCommGroup.zmodEvalHom hp2G y
            let ψ : S →+ G := fy.comp (r.comp S.subtype)
            have hψu : ψ ⟨u, huS⟩ = y := by
              simp [ψ, hr, fy, AddCommGroup.zmodEvalHom_one]
            exact hψu ▸ (isStronglyInvariant_iff S).mp hS ψ ⟨u, huS⟩
        refine ⟨inferInstance, fun S₁ S₂ hS₁ h1b h1t hS₂ h2b h2t ↦ ?_⟩
        rw [huniq S₁ hS₁ h1b h1t, huniq S₂ hS₂ h2b h2t]
        exact ⟨AddEquiv.refl _⟩

end TorsionAndElementary

end Papers.arxiv_2307_16224
