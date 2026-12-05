module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adolfo Ballester-Bolinches, Ramón Esteban-Romero, Maria Ferrara, Vicent Pérez-Calabuig, and
Marco Trombetti, "Central nilpotency of left skew braces and solutions of the Yang–Baxter
equation", arXiv:2310.07474, https://arxiv.org/abs/2310.07474 (Pacific J. Math. 335 (2025), 1,
https://doi.org/10.2140/pjm.2025.335.1). Original paper copyright (c) 2023-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2310_07474.Defs
public import Papers.arxiv_2310_07474.TransfiniteSeries

/-!
# Generalized Central Nilpotency Classes, Chains, and Restricted Direct Products

Complete chains, $c$-series, $\zeta$-nilpotent braces, ascending $c$-series, hypercentral braces,
hypercentral length, central nilpotency class, locally centrally nilpotent braces, chief chains,
ascending chief series, and restricted direct products of skew left braces from Section 4 of
arXiv:2310.07474.

## Main declarations

- **Chains and series**: `Papers.arxiv_2310_07474.IsCompleteChain`,
  `Papers.arxiv_2310_07474.IsConsecutive`, `Papers.arxiv_2310_07474.IsCSeries`,
  `Papers.arxiv_2310_07474.IsZetaNilpotent`, `Papers.arxiv_2310_07474.IsChiefChain`,
  `Papers.arxiv_2310_07474.exists_isChiefChain`,
  `Papers.arxiv_2310_07474.IsAscendingCSeries`,
  `Papers.arxiv_2310_07474.IsAscendingChiefSeries`.
- **Generalized nilpotency classes**: `Papers.arxiv_2310_07474.centralNilpotencyClass`,
  `Papers.arxiv_2310_07474.IsLocallyCentrallyNilpotent`,
  `Papers.arxiv_2310_07474.IsHypercentral`,
  `Papers.arxiv_2310_07474.hypercentralLength`,
  `Papers.arxiv_2310_07474.IsHypercentral.isZetaNilpotent`.
- **Restricted direct products**: `Papers.arxiv_2310_07474.finitelySupportedPi`,
  `Papers.arxiv_2310_07474.isLocallyCentrallyNilpotent_finitelySupportedPi`.

## Source correspondence

- `main.tex` (arXiv:2310.07474):
  - `\label{sec:nilp}` (Central nilpotency of braces): `IsCompleteChain`, `IsConsecutive`,
    `IsCSeries`, `IsZetaNilpotent`, `centralNilpotencyClass`, `IsLocallyCentrallyNilpotent`,
    `IsChiefChain`, `exists_isChiefChain`, `IsAscendingCSeries`, `IsHypercentral`,
    `hypercentralLength`, `IsAscendingChiefSeries`, `finitelySupportedPi`,
    `isLocallyCentrallyNilpotent_finitelySupportedPi`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_07474

open PaperLib SkewLeftBrace PaperLib.SkewLeftBrace

/-! ### 1. Complete Chains, $c$-Series, $\zeta$-Nilpotency, and Local Central Nilpotency -/

section NilpotencyClasses

/-- A set `𝒮` in a complete lattice is a **complete chain** if it is a chain closed under
arbitrary suprema and infima of its subsets. -/
def IsCompleteChain {α : Type*} [CompleteLattice α] (𝒮 : Set α) : Prop :=
  IsChain (· ≤ ·) 𝒮 ∧ ∀ T ⊆ 𝒮, sSup T ∈ 𝒮 ∧ sInf T ∈ 𝒮

theorem isCompleteChain_def {α : Type*} [CompleteLattice α] (𝒮 : Set α) :
    IsCompleteChain 𝒮 = (IsChain (· ≤ ·) 𝒮 ∧ ∀ T ⊆ 𝒮, sSup T ∈ 𝒮 ∧ sInf T ∈ 𝒮) := by rfl

@[simp, grind =]
theorem isCompleteChain_iff {α : Type*} [CompleteLattice α] {𝒮 : Set α} :
    IsCompleteChain 𝒮 ↔ IsChain (· ≤ ·) 𝒮 ∧ ∀ T ⊆ 𝒮, sSup T ∈ 𝒮 ∧ sInf T ∈ 𝒮 := Iff.rfl

/-- Two elements `J` and `I` are **consecutive** in `𝒮` if `J ∈ 𝒮`, `I ∈ 𝒮`, `J < I`, and no
element of `𝒮` lies strictly between `J` and `I`. -/
def IsConsecutive {α : Type*} [PartialOrder α] (𝒮 : Set α) (J I : α) : Prop :=
  J ∈ 𝒮 ∧ I ∈ 𝒮 ∧ J < I ∧ ∀ C ∈ 𝒮, ¬ (J < C ∧ C < I)

theorem isConsecutive_def {α : Type*} [PartialOrder α] (𝒮 : Set α) (J I : α) :
    IsConsecutive 𝒮 J I = (J ∈ 𝒮 ∧ I ∈ 𝒮 ∧ J < I ∧ ∀ C ∈ 𝒮, ¬ (J < C ∧ C < I)) := by rfl

@[simp, grind =]
theorem isConsecutive_iff {α : Type*} [PartialOrder α] {𝒮 : Set α} {J I : α} :
    IsConsecutive 𝒮 J I ↔ J ∈ 𝒮 ∧ I ∈ 𝒮 ∧ J < I ∧ ∀ C ∈ 𝒮, ¬ (J < C ∧ C < I) := Iff.rfl

section GeneralUniverse

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

/-- A (complete) **$c$-series** of $A$ is a complete chain `𝒮` of ideals containing `⊥` and `⊤`
whose consecutive factors are central (`Ideal.IsCFactor I J`). -/
def IsCSeries (𝒮 : Set (Ideal A)) : Prop :=
  IsCompleteChain 𝒮 ∧ ⊥ ∈ 𝒮 ∧ ⊤ ∈ 𝒮 ∧ ∀ J I, IsConsecutive 𝒮 J I → Ideal.IsCFactor I J

theorem isCSeries_def (𝒮 : Set (Ideal A)) : IsCSeries 𝒮 =
    (IsCompleteChain 𝒮 ∧ ⊥ ∈ 𝒮 ∧ ⊤ ∈ 𝒮 ∧ ∀ J I, IsConsecutive 𝒮 J I → Ideal.IsCFactor I J) := by rfl

@[simp, grind =]
theorem isCSeries_iff {𝒮 : Set (Ideal A)} : IsCSeries 𝒮 ↔
    IsCompleteChain 𝒮 ∧ ⊥ ∈ 𝒮 ∧ ⊤ ∈ 𝒮 ∧ ∀ J I, IsConsecutive 𝒮 J I → Ideal.IsCFactor I J := Iff.rfl

variable (A) in
/-- A skew left brace $A$ is **$\zeta$-nilpotent** if it admits a $c$-series. -/
def IsZetaNilpotent : Prop := ∃ 𝒮 : Set (Ideal A), IsCSeries 𝒮

variable (A) in
theorem isZetaNilpotent_def : IsZetaNilpotent A = (∃ 𝒮 : Set (Ideal A), IsCSeries 𝒮) := by rfl

variable (A) in
@[simp, grind =]
theorem isZetaNilpotent_iff :
    IsZetaNilpotent A ↔ ∃ 𝒮 : Set (Ideal A), IsCSeries 𝒮 := Iff.rfl

variable (A) in
/-- The **central nilpotency class** `centralNilpotencyClass A : ℕ` of $A$. -/
noncomputable def centralNilpotencyClass : ℕ := sInf {n : ℕ | upperCentralSeries A n = ⊤}

variable (A) in
theorem centralNilpotencyClass_def :
    centralNilpotencyClass A = sInf {n : ℕ | upperCentralSeries A n = ⊤} := by rfl

/-- In a centrally nilpotent skew left brace $A$, $\zeta_{n_c(A)}(A) = \top$. -/
theorem upperCentralSeries_centralNilpotencyClass_eq_top [hA : IsCentrallyNilpotent A] :
    upperCentralSeries A (centralNilpotencyClass A) = ⊤ :=
  Nat.sInf_mem (s := {n : ℕ | upperCentralSeries A n = ⊤}) ((isCentrallyNilpotent_iff A).mp hA)

/-- Minimality of `centralNilpotencyClass A`. -/
theorem centralNilpotencyClass_le_of_upperCentralSeries_eq_top {n : ℕ}
    (hn : upperCentralSeries A n = ⊤) : centralNilpotencyClass A ≤ n := Nat.sInf_le hn

variable (A) in
/-- A skew left brace $A$ is **locally centrally nilpotent** if every finitely generated subbrace
of $A$ is centrally nilpotent. -/
def IsLocallyCentrallyNilpotent : Prop := ∀ S : Subbrace A, IsFGSubbrace S → IsCentrallyNilpotent S

variable (A) in
theorem isLocallyCentrallyNilpotent_def :
    IsLocallyCentrallyNilpotent A =
      (∀ S : Subbrace A, IsFGSubbrace S → IsCentrallyNilpotent S) := by rfl

variable (A) in
@[simp, grind =]
theorem isLocallyCentrallyNilpotent_iff :
    IsLocallyCentrallyNilpotent A ↔
      ∀ S : Subbrace A, IsFGSubbrace S → IsCentrallyNilpotent S := Iff.rfl

/-- Every centrally nilpotent skew left brace is locally centrally nilpotent. -/
theorem isCentrallyNilpotent_isLocallyCentrallyNilpotent [IsCentrallyNilpotent A] :
    IsLocallyCentrallyNilpotent A := fun S _ ↦ instIsCentrallyNilpotentSubtype S

/-- Every subbrace of a locally centrally nilpotent skew left brace is locally centrally
nilpotent. -/
theorem IsLocallyCentrallyNilpotent.subbrace (hA : IsLocallyCentrallyNilpotent A) (S : Subbrace A) :
    IsLocallyCentrallyNilpotent S := by
  intro T hT
  have hcent : IsCentrallyNilpotent (T.map S.subtype) := hA (T.map S.subtype) (hT.map S.subtype)
  let φ : SkewLeftBraceHom T (T.map S.subtype) :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      map_zero' := by rfl
      map_add' := fun _ _ ↦ rfl
      map_one' := by rfl
      map_mul' := fun _ _ ↦ rfl }
  have hφ_inj : Function.Injective φ := fun x y hxy ↦
    Subtype.ext (Subtype.ext (congrArg Subtype.val hxy : (φ x : A) = (φ y : A)))
  let e := SkewLeftBraceEquiv.ofBijective φ
    ⟨hφ_inj, fun ⟨_, u, hu, hEq⟩ ↦ ⟨⟨u, hu⟩, Subtype.ext hEq⟩⟩
  exact (isCentrallyNilpotent_congr e).mpr hcent

/-- Surjective skew left brace homomorphisms preserve local central nilpotency. -/
theorem IsLocallyCentrallyNilpotent.of_surjective (hA : IsLocallyCentrallyNilpotent A)
    (f : SkewLeftBraceHom A B) (hf : Function.Surjective f) :
    IsLocallyCentrallyNilpotent B := by
  classical
  intro T hT; obtain ⟨s, rfl⟩ := isFGSubbrace_iff.mp hT
  let pre : Finset A := s.image (Function.surjInv hf)
  let S : Subbrace A := Subbrace.closure (pre : Set A)
  have : IsCentrallyNilpotent S := hA S (isFGSubbrace_iff.mpr ⟨pre, rfl⟩)
  have hmap : S.map f = Subbrace.closure (s : Set B) := by
    rw [map_subbrace_closure]; congr 1; ext b
    simp only [pre, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    refine ⟨?_, fun hb ↦ ⟨Function.surjInv hf b, ⟨b, hb, rfl⟩, Function.surjInv_eq hf b⟩⟩
    rintro ⟨_, ⟨b', hb', rfl⟩, hEq⟩; rw [Function.surjInv_eq hf] at hEq; exact hEq ▸ hb'
  let φ : SkewLeftBraceHom S (Subbrace.closure (s : Set B)) :=
    { toFun := fun x ↦ ⟨f x.1, hmap ▸ ⟨x.1, x.2, rfl⟩⟩
      map_zero' := Subtype.ext f.map_zero, map_add' := fun x y ↦ Subtype.ext (f.map_add x.1 y.1)
      map_one' := Subtype.ext f.map_one, map_mul' := fun x y ↦ Subtype.ext (f.map_mul x.1 y.1) }
  exact IsCentrallyNilpotent.of_surjective φ fun ⟨b, hb⟩ ↦ by
    obtain ⟨a, ha, rfl⟩ := (Subbrace.mem_map).mp (hmap.symm ▸ hb); exact ⟨⟨a, ha⟩, rfl⟩

/-- Every quotient of a locally centrally nilpotent skew left brace is locally centrally
nilpotent. -/
theorem IsLocallyCentrallyNilpotent.quotient (hA : IsLocallyCentrallyNilpotent A) (I : Ideal A) :
    IsLocallyCentrallyNilpotent (A ⧸ I.toAddSubgroup) :=
  hA.of_surjective (Ideal.Quotient.mk I) (Ideal.Quotient.mk_surjective I)

/-- A (complete) **chief chain** of $A$ is a complete chain `𝒮` of ideals containing `⊥` and `⊤`
whose consecutive steps are chief steps (`Ideal.IsChiefStep J I`). -/
def IsChiefChain (𝒮 : Set (Ideal A)) : Prop :=
  IsCompleteChain 𝒮 ∧ ⊥ ∈ 𝒮 ∧ ⊤ ∈ 𝒮 ∧ ∀ J I, IsConsecutive 𝒮 J I → Ideal.IsChiefStep J I

theorem isChiefChain_def (𝒮 : Set (Ideal A)) :
    IsChiefChain 𝒮 = (IsCompleteChain 𝒮 ∧ ⊥ ∈ 𝒮 ∧ ⊤ ∈ 𝒮 ∧
      ∀ J I, IsConsecutive 𝒮 J I → Ideal.IsChiefStep J I) := by rfl

@[simp, grind =]
theorem isChiefChain_iff {𝒮 : Set (Ideal A)} :
    IsChiefChain 𝒮 ↔ IsCompleteChain 𝒮 ∧ ⊥ ∈ 𝒮 ∧ ⊤ ∈ 𝒮 ∧
      ∀ J I, IsConsecutive 𝒮 J I → Ideal.IsChiefStep J I := Iff.rfl

/-- Every maximal chain in a complete lattice is complete and contains `⊥` and `⊤`. -/
theorem isMaxChain_complete {α : Type*} [CompleteLattice α] {𝒮 : Set α}
    (hmax : IsMaxChain (· ≤ ·) 𝒮) : IsCompleteChain 𝒮 ∧ ⊥ ∈ 𝒮 ∧ ⊤ ∈ 𝒮 := by
  have hmem : ∀ x : α, (∀ y ∈ 𝒮, y ≤ x ∨ x ≤ y) → x ∈ 𝒮 := fun x hx ↦ by
    have heq : 𝒮 = insert x 𝒮 := hmax.2 (hmax.1.insert fun y hy _ ↦ (hx y hy).symm)
      (Set.subset_insert x 𝒮)
    rw [heq]; exact Set.mem_insert x 𝒮
  refine ⟨⟨hmax.1, fun T hT ↦ ⟨?_, ?_⟩⟩, hmem ⊥ fun _ _ ↦ Or.inr bot_le,
    hmem ⊤ fun _ _ ↦ Or.inl le_top⟩
  · refine hmem (sSup T) fun y hy ↦ ?_
    by_cases hle : ∀ t ∈ T, t ≤ y
    · exact Or.inr (sSup_le hle)
    · push Not at hle; obtain ⟨t, ht, hnty⟩ := hle
      exact (hmax.1.total (hT ht) hy).resolve_left hnty |>.trans (le_sSup ht) |> Or.inl
  · refine hmem (sInf T) fun y hy ↦ ?_
    by_cases hle : ∀ t ∈ T, y ≤ t
    · exact Or.inl (le_sInf hle)
    · push Not at hle; obtain ⟨t, ht, hnyt⟩ := hle
      exact (sInf_le ht).trans ((hmax.1.total (hT ht) hy).resolve_right hnyt) |> Or.inr

variable (A) in
/-- By Zorn's lemma, every skew left brace $A$ admits a complete chief chain of ideals. -/
theorem exists_isChiefChain : ∃ 𝒮 : Set (Ideal A), IsCompleteChain 𝒮 ∧ IsChiefChain 𝒮 := by
  have hemp : IsChain (· ≤ ·) (∅ : Set (Ideal A)) := fun _ h ↦ h.elim
  obtain ⟨𝒮, hmax, _⟩ := hemp.exists_maxChain
  obtain ⟨hcomp, hbot, htop⟩ := isMaxChain_complete hmax
  refine ⟨𝒮, hcomp, hcomp, hbot, htop, fun J I ⟨hJ, hI, hJI, hno⟩ ↦ ?_⟩
  rw [Ideal.isChiefStep_iff_lt_and_forall_le]
  refine ⟨hJI, fun K hJK hKI ↦ ?_⟩
  have hK_mem : K ∈ 𝒮 := by
    have hch : IsChain (· ≤ ·) (insert K 𝒮) := hmax.1.insert fun C hC _ ↦ by
      rcases hmax.1.total hC hJ with hCJ | hJC
      · exact Or.inr (hCJ.trans hJK)
      · rcases hmax.1.total hI hC with hIC | hCI
        · exact Or.inl (hKI.trans hIC)
        · rcases eq_or_lt_of_le hJC with rfl | hJltC
          · exact Or.inr hJK
          · rcases eq_or_lt_of_le hCI with rfl | hCltI
            · exact Or.inl hKI
            · exact (hno C hC ⟨hJltC, hCltI⟩).elim
    have heq : 𝒮 = insert K 𝒮 := hmax.2 hch (Set.subset_insert K 𝒮)
    rw [heq]; exact Set.mem_insert K 𝒮
  rcases eq_or_lt_of_le hJK with rfl | hJltK
  · exact Or.inl rfl
  · rcases eq_or_lt_of_le hKI with rfl | hKltI
    · exact Or.inr rfl
    · exact (hno K hK_mem ⟨hJltK, hKltI⟩).elim

/-- Directed-union membership in the supremum of a nonempty chain of ideals. -/
theorem mem_sSup_chain_ideal_iff {𝒮 : Set (Ideal A)} (hchain : IsChain (· ≤ ·) 𝒮)
    (hne : 𝒮.Nonempty) {a : A} : a ∈ sSup 𝒮 ↔ ∃ K ∈ 𝒮, a ∈ K := by
  have heq : sSup 𝒮 = sSup {I : Ideal A | ∃ K : 𝒮, I = K.1} := by
    congr 1; ext I; exact ⟨fun h ↦ ⟨⟨I, h⟩, rfl⟩, fun ⟨⟨_, h⟩, hEq⟩ ↦ hEq ▸ h⟩
  rw [heq, mem_sSup_directed_ideal_iff
    (fun ⟨K₁, h₁⟩ ⟨K₂, h₂⟩ ↦ (hchain.total h₁ h₂).elim
      (fun h ↦ ⟨⟨K₂, h₂⟩, h, le_rfl⟩) (fun h ↦ ⟨⟨K₁, h₁⟩, le_rfl, h⟩))
    (hne.elim fun K hK ↦ ⟨⟨K, hK⟩⟩)]
  exact ⟨fun ⟨⟨K, hK⟩, ha⟩ ↦ ⟨K, hK, ha⟩, fun ⟨K, hK, ha⟩ ↦ ⟨⟨K, hK⟩, ha⟩⟩

/-- Every subbrace of a $\zeta$-nilpotent skew left brace is $\zeta$-nilpotent. -/
theorem IsZetaNilpotent.subbrace (hA : IsZetaNilpotent A) (S : Subbrace A) :
    IsZetaNilpotent S := by
  obtain ⟨𝒮, ⟨hchain, hcomp⟩, hbot, htop, hcf⟩ := hA
  let f : Ideal A → Ideal S := fun I ↦ I.comap S.subtype
  have hf_mono : Monotone f := fun _ _ h _ hx ↦ h hx
  have hf_bot : f ⊥ = ⊥ := Ideal.ext fun x ↦ by
    simp only [f, Ideal.mem_comap, Subbrace.subtype_apply, Ideal.mem_bot, Subtype.ext_iff]; rfl
  have hf_top : f ⊤ = ⊤ := Ideal.ext fun x ↦ by simp [f]
  have hf_sSup : ∀ T ⊆ 𝒮, f (sSup T) = sSup (f '' T) := fun T hT ↦ by
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp [hf_bot]
    · refine le_antisymm (fun x hx ↦ ?_) (sSup_le fun _ ⟨K, hK, hEq⟩ ↦ hEq ▸ hf_mono (le_sSup hK))
      obtain ⟨K, hK, hxK⟩ := (mem_sSup_chain_ideal_iff (hchain.mono hT) hne).mp hx
      exact le_sSup (s := f '' T) ⟨K, hK, rfl⟩ hxK
  have hf_sInf : ∀ T ⊆ 𝒮, f (sInf T) = sInf (f '' T) := fun T _ ↦ by
    ext x; simp only [f, Ideal.mem_comap, Subbrace.subtype_apply, Ideal.mem_sInf, Set.mem_image]
    exact ⟨fun h _ ⟨K, hK, hEq⟩ ↦ hEq ▸ h K hK, fun h K hK ↦ h (f K) ⟨K, hK, rfl⟩⟩
  let 𝒯 : Set (Ideal S) := f '' 𝒮
  have hT_comp : IsCompleteChain 𝒯 := by
    refine ⟨fun _ ⟨K₁, h₁, hEq₁⟩ _ ⟨K₂, h₂, hEq₂⟩ _ ↦
      hEq₁ ▸ hEq₂ ▸ (hchain.total h₁ h₂).imp (hf_mono ·) (hf_mono ·), fun U hU ↦ ?_⟩
    let T : Set (Ideal A) := {K ∈ 𝒮 | f K ∈ U}
    have hfT_eq : f '' T = U := Set.ext fun M ↦
      ⟨fun ⟨_, hK, hEq⟩ ↦ hEq ▸ hK.2, fun hM ↦ let ⟨K, hK, hEq⟩ := hU hM; ⟨K, ⟨hK, hEq ▸ hM⟩, hEq⟩⟩
    exact ⟨by rw [← hfT_eq, ← hf_sSup T fun _ h ↦ h.1]
              exact ⟨sSup T, (hcomp T fun _ h ↦ h.1).1, rfl⟩,
      by rw [← hfT_eq, ← hf_sInf T fun _ h ↦ h.1]; exact ⟨sInf T, (hcomp T fun _ h ↦ h.1).2, rfl⟩⟩
  refine ⟨𝒯, hT_comp, ⟨⊥, hbot, hf_bot⟩, ⟨⊤, htop, hf_top⟩, ?_⟩
  rintro J' I' ⟨⟨J₀, hJ₀, rfl⟩, ⟨I₀, hI₀, rfl⟩, hlt, hno⟩
  let 𝒮_low : Set (Ideal A) := {K ∈ 𝒮 | f K ≤ f J₀}
  let 𝒮_high : Set (Ideal A) := {K ∈ 𝒮 | f I₀ ≤ f K}
  let J : Ideal A := sSup 𝒮_low; let I : Ideal A := sInf 𝒮_high
  have hfJ_eq : f J = f J₀ := by
    rw [hf_sSup 𝒮_low fun _ h ↦ h.1]
    exact le_antisymm (sSup_le fun _ ⟨_, hK, hEq⟩ ↦ hEq ▸ hK.2) (le_sSup ⟨J₀, ⟨hJ₀, le_rfl⟩, rfl⟩)
  have hfI_eq : f I = f I₀ := by
    rw [hf_sInf 𝒮_high fun _ h ↦ h.1]
    exact le_antisymm (sInf_le ⟨I₀, ⟨hI₀, le_rfl⟩, rfl⟩)
      (le_sInf fun _ ⟨_, hK, hEq⟩ ↦ hEq ▸ hK.2)
  have hJI_le : J ≤ I := sSup_le fun K₁ h₁ ↦ le_sInf fun K₂ h₂ ↦
    (hchain.total h₁.1 h₂.1).resolve_right fun h ↦
      not_le_of_gt hlt (h₂.2.trans ((hf_mono h).trans h₁.2))
  have hJltI : J < I := lt_of_le_of_ne hJI_le fun hEq ↦ hlt.ne (hfJ_eq.symm.trans (hEq ▸ hfI_eq))
  have hconsec : IsConsecutive 𝒮 J I :=
    ⟨(hcomp 𝒮_low fun _ h ↦ h.1).1, (hcomp 𝒮_high fun _ h ↦ h.1).2, hJltI, fun C hC ⟨hJC, hCI⟩ ↦ by
      rcases eq_or_lt_of_le (hfJ_eq ▸ hf_mono hJC.le) with h1 | h1
      · exact hJC.not_ge (le_sSup ⟨hC, h1.symm.le⟩)
      · rcases eq_or_lt_of_le (hfI_eq ▸ hf_mono hCI.le) with h2 | h2
        · exact hCI.not_ge (sInf_le ⟨hC, h2.symm.le⟩)
        · exact hno (f C) ⟨C, hC, rfl⟩ ⟨h1, h2⟩⟩
  have hcom := (Ideal.isCFactor_iff_idealCommutator_top_le.mp (hcf J I hconsec)).2
  rw [Ideal.isCFactor_iff_idealCommutator_top_le]; refine ⟨hlt.le, ?_⟩
  rw [← hfI_eq, ← hfJ_eq, idealCommutator_le_iff, starSubgroup_le_iff, starSubgroup_le_iff,
    addCommSubgroup_le_iff]
  exact ⟨fun x hx y _ ↦ hcom (star_mem_idealCommutator_left hx (Ideal.mem_top y.1)),
    fun y _ x hx ↦ hcom (star_mem_idealCommutator_right hx (Ideal.mem_top y.1)),
    fun x hx y _ ↦ hcom (addComm_mem_idealCommutator hx (Ideal.mem_top y.1))⟩

end GeneralUniverse

/-! ### 2. Ascending $c$-Series, Hypercentrality, and Ascending Chief Series -/

section OrdinalUniverse

universe u

variable {A B : Type u} [SkewLeftBrace A] [SkewLeftBrace B]

/-- Every ordinal is zero, a successor, or a limit ordinal. -/
theorem ordinal_zero_or_succ_or_limit (γ : Ordinal.{u}) :
    γ = 0 ∨ (∃ δ : Ordinal.{u}, γ = δ + 1) ∨ Order.IsSuccLimit γ :=
  Ordinal.limitRecOn γ (Or.inl rfl) (fun δ _ ↦ Or.inr (Or.inl ⟨δ, rfl⟩))
    (fun _ ho _ ↦ Or.inr (Or.inr ho))

/-- Directed-union membership in the limit supremum of a monotone ordinal-indexed chain of
ideals. -/
theorem mem_sSup_limit_ideal_iff {I : Ordinal.{u} → Ideal A} (hmono : Monotone I)
    {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) {x : A} :
    x ∈ sSup {K : Ideal A | ∃ β < o, K = I β} ↔ ∃ β < o, x ∈ I β := by
  have hset : {K : Ideal A | ∃ β < o, K = I β} =
      {K : Ideal A | ∃ β : {β : Ordinal.{u} // β < o}, K = I β.1} := by
    ext K; exact ⟨fun ⟨β, hβ, h⟩ ↦ ⟨⟨β, hβ⟩, h⟩, fun ⟨⟨β, hβ⟩, h⟩ ↦ ⟨β, hβ, h⟩⟩
  rw [hset, mem_sSup_directed_ideal_iff
    (fun ⟨β₁, h₁⟩ ⟨β₂, h₂⟩ ↦ ⟨⟨max β₁ β₂, max_lt h₁ h₂⟩, hmono (le_max_left _ _),
      hmono (le_max_right _ _)⟩) ⟨⟨0, ho.bot_lt⟩⟩]
  exact ⟨fun ⟨⟨β, hβ⟩, hx⟩ ↦ ⟨β, hβ, hx⟩, fun ⟨β, hβ, hx⟩ ↦ ⟨⟨β, hβ⟩, hx⟩⟩

variable (A) in
/-- An **ascending $c$-series** of length $\mu : \mathrm{Ordinal}.\{u\}$ of $A$. -/
def IsAscendingCSeries (μ : Ordinal.{u}) (I : Ordinal.{u} → Ideal A) : Prop :=
  Monotone I ∧ I 0 = ⊥ ∧ I μ = ⊤ ∧ (∀ α < μ, Ideal.IsCFactor (I (α + 1)) (I α)) ∧
    (∀ o ≤ μ, Order.IsSuccLimit o → I o = sSup {K : Ideal A | ∃ β < o, K = I β})

theorem isAscendingCSeries_def (μ : Ordinal.{u}) (I : Ordinal.{u} → Ideal A) :
    IsAscendingCSeries A μ I = (Monotone I ∧ I 0 = ⊥ ∧ I μ = ⊤ ∧
      (∀ α < μ, Ideal.IsCFactor (I (α + 1)) (I α)) ∧
      (∀ o ≤ μ, Order.IsSuccLimit o → I o = sSup {K : Ideal A | ∃ β < o, K = I β})) := by rfl

@[simp, grind =]
theorem isAscendingCSeries_iff {μ : Ordinal.{u}} {I : Ordinal.{u} → Ideal A} :
    IsAscendingCSeries A μ I ↔ Monotone I ∧ I 0 = ⊥ ∧ I μ = ⊤ ∧
      (∀ α < μ, Ideal.IsCFactor (I (α + 1)) (I α)) ∧
      (∀ o ≤ μ, Order.IsSuccLimit o → I o = sSup {K : Ideal A | ∃ β < o, K = I β}) := Iff.rfl

variable (A) in
/-- A skew left brace $A$ is **hypercentral** if it admits an ascending $c$-series. -/
def IsHypercentral : Prop :=
  ∃ (μ : Ordinal.{u}) (I : Ordinal.{u} → Ideal A), IsAscendingCSeries A μ I

variable (A) in
theorem isHypercentral_def : IsHypercentral A =
    (∃ (μ : Ordinal.{u}) (I : Ordinal.{u} → Ideal A), IsAscendingCSeries A μ I) := by rfl

variable (A) in
@[simp, grind =]
theorem isHypercentral_iff : IsHypercentral A ↔
    ∃ (μ : Ordinal.{u}) (I : Ordinal.{u} → Ideal A), IsAscendingCSeries A μ I := Iff.rfl

variable (A) in
/-- The **hypercentral length** $n_c(A)$ (`hypercentralLength A : Ordinal.{u}`) of $A$. -/
noncomputable def hypercentralLength : Ordinal.{u} :=
  sInf {μ : Ordinal.{u} | ∃ I : Ordinal.{u} → Ideal A, IsAscendingCSeries A μ I}

variable (A) in
theorem hypercentralLength_def : hypercentralLength A =
    sInf {μ : Ordinal.{u} | ∃ I : Ordinal.{u} → Ideal A, IsAscendingCSeries A μ I} := by rfl

variable (A) in
/-- An **ascending chief series** of length $\mu : \mathrm{Ordinal}.\{u\}$ of $A$. -/
def IsAscendingChiefSeries (μ : Ordinal.{u}) (I : Ordinal.{u} → Ideal A) : Prop :=
  Monotone I ∧ I 0 = ⊥ ∧ I μ = ⊤ ∧ (∀ α < μ, Ideal.IsChiefStep (I α) (I (α + 1))) ∧
    (∀ o ≤ μ, Order.IsSuccLimit o → I o = sSup {K : Ideal A | ∃ β < o, K = I β})

theorem isAscendingChiefSeries_def (μ : Ordinal.{u}) (I : Ordinal.{u} → Ideal A) :
    IsAscendingChiefSeries A μ I = (Monotone I ∧ I 0 = ⊥ ∧ I μ = ⊤ ∧
      (∀ α < μ, Ideal.IsChiefStep (I α) (I (α + 1))) ∧
      (∀ o ≤ μ, Order.IsSuccLimit o → I o = sSup {K : Ideal A | ∃ β < o, K = I β})) := by rfl

@[simp, grind =]
theorem isAscendingChiefSeries_iff {μ : Ordinal.{u}} {I : Ordinal.{u} → Ideal A} :
    IsAscendingChiefSeries A μ I ↔ Monotone I ∧ I 0 = ⊥ ∧ I μ = ⊤ ∧
      (∀ α < μ, Ideal.IsChiefStep (I α) (I (α + 1))) ∧
      (∀ o ≤ μ, Order.IsSuccLimit o → I o = sSup {K : Ideal A | ∃ β < o, K = I β}) := Iff.rfl

/-- Every term of an ascending $c$-series satisfies $I_\alpha \le \zeta_\alpha(A)$. -/
theorem IsAscendingCSeries.le_transfiniteUpperCentral {μ : Ordinal.{u}}
    {I : Ordinal.{u} → Ideal A} (hI : IsAscendingCSeries A μ I) {α : Ordinal.{u}} (hα : α ≤ μ) :
    I α ≤ transfiniteUpperCentral A α := by
  refine Ordinal.limitRecOn α
    (motive := fun α ↦ α ≤ μ → I α ≤ transfiniteUpperCentral A α) ?_ ?_ ?_ hα
  · intro _; rw [hI.2.1, transfiniteUpperCentral_zero]
  · intro β ih hβ1
    have hβ : β < μ := lt_of_lt_of_le (Order.lt_succ β) hβ1
    have hcom : idealCommutator (I (β + 1)) ⊤ ≤ transfiniteUpperCentral A β :=
      (Ideal.isCFactor_iff_idealCommutator_top_le.mp (hI.2.2.2.1 β hβ)).2.trans (ih hβ.le)
    intro x hx; rw [mem_transfiniteUpperCentral_add_one_iff]
    exact ⟨fun b ↦ hcom (star_mem_idealCommutator_left hx (Ideal.mem_top b)),
      fun b ↦ hcom (star_mem_idealCommutator_right hx (Ideal.mem_top b)),
      fun b ↦ hcom (addComm_mem_idealCommutator hx (Ideal.mem_top b))⟩
  · intro o ho ih hoμ
    rw [hI.2.2.2.2 o hoμ ho, transfiniteUpperCentral_limit A ho]
    exact sSup_le fun _ ⟨β, hβ, hEq⟩ ↦
      hEq ▸ (ih β hβ (hβ.le.trans hoμ)).trans (le_sSup ⟨β, hβ, rfl⟩)

/-- Every centrally nilpotent skew left brace is hypercentral. -/
theorem isCentrallyNilpotent_isHypercentral [hA : IsCentrallyNilpotent A] : IsHypercentral A := by
  obtain ⟨n, hn⟩ := (isCentrallyNilpotent_iff A).mp hA
  refine ⟨(n : Ordinal.{u}), transfiniteUpperCentral A, transfiniteUpperCentral_mono,
    transfiniteUpperCentral_zero A, by rwa [transfiniteUpperCentral_natCast],
    fun α _ ↦ ⟨le_transfiniteUpperCentral_add_one α, ?_⟩,
    fun o _ ho ↦ transfiniteUpperCentral_limit A ho⟩
  rintro _ ⟨a, ha, rfl⟩; rw [transfiniteUpperCentral_add_one] at ha; exact ha

/-- Every hypercentral skew left brace is $\zeta$-nilpotent. -/
theorem IsHypercentral.isZetaNilpotent (hA : IsHypercentral A) : IsZetaNilpotent A := by
  obtain ⟨μ, I, hmono, h0, hμ, hcf, hlim⟩ := hA
  let 𝒮 : Set (Ideal A) := {K : Ideal A | ∃ α ≤ μ, K = I α}
  have hchain : IsChain (· ≤ ·) 𝒮 := fun _ ⟨α, _, hα⟩ _ ⟨β, _, hβ⟩ _ ↦
    hα ▸ hβ ▸ (le_total α β).imp (hmono ·) (hmono ·)
  have hcomp : IsCompleteChain 𝒮 := by
    refine ⟨hchain, fun T hT ↦ ⟨?_, ?_⟩⟩
    · rcases T.eq_empty_or_nonempty with rfl | _
      · rw [sSup_empty]; exact ⟨0, bot_le, h0.symm⟩
      · let S : Set Ordinal.{u} := {α : Ordinal.{u} | α ≤ μ ∧ ∀ K ∈ T, K ≤ I α}
        have hγ_mem : sInf S ∈ S := csInf_mem ⟨μ, le_rfl, fun _ _ ↦ hμ.symm ▸ le_top⟩
        refine ⟨sInf S, hγ_mem.1, le_antisymm (sSup_le hγ_mem.2) ?_⟩
        rcases ordinal_zero_or_succ_or_limit (sInf S) with h0γ | ⟨⟨δ, hδEq⟩ | hlimγ⟩
        · rw [h0γ, h0]; exact bot_le
        · have hδ_lt : δ < sInf S := by rw [hδEq, ← Order.succ_eq_add_one]; exact Order.lt_succ δ
          have hnotub : ¬ (∀ K ∈ T, K ≤ I δ) := fun hub ↦
            (not_le_of_gt hδ_lt) (csInf_le' (s := S) ⟨hδ_lt.le.trans hγ_mem.1, hub⟩)
          push Not at hnotub; obtain ⟨K, hKT, hnotle⟩ := hnotub; obtain ⟨α, _, rfl⟩ := hT hKT
          have hδltα : δ < α := by by_contra hnot; push Not at hnot; exact hnotle (hmono hnot)
          have hγleα : sInf S ≤ α := by rw [hδEq]; exact Order.add_one_le_of_lt hδltα
          exact (hmono hγleα).trans (le_sSup hKT)
        · rw [hlim (sInf S) hγ_mem.1 hlimγ]
          refine sSup_le fun _ ⟨δ, hδ, hEq⟩ ↦ hEq ▸ ?_
          have hnotub : ¬ (∀ K ∈ T, K ≤ I δ) := fun hub ↦
            (not_le_of_gt hδ) (csInf_le' (s := S) ⟨hδ.le.trans hγ_mem.1, hub⟩)
          push Not at hnotub; obtain ⟨K, hKT, hnotle⟩ := hnotub; obtain ⟨α, _, rfl⟩ := hT hKT
          have hδleα : δ ≤ α := by by_contra hnot; push Not at hnot; exact hnotle (hmono hnot.le)
          exact (hmono hδleα).trans (le_sSup hKT)
    · rcases T.eq_empty_or_nonempty with rfl | hne
      · rw [sInf_empty]; exact ⟨μ, le_rfl, hμ.symm⟩
      · let S : Set Ordinal.{u} := {α : Ordinal.{u} | α ≤ μ ∧ I α ∈ T}
        have hγ_mem : sInf S ∈ S := csInf_mem (hne.elim fun K hK ↦
          let ⟨α, hα, hEq⟩ := hT hK; ⟨α, hα, hEq ▸ hK⟩)
        refine ⟨sInf S, hγ_mem.1, le_antisymm (sInf_le hγ_mem.2) (le_sInf fun K hK ↦ ?_)⟩
        obtain ⟨α, hα, rfl⟩ := hT hK; exact hmono (csInf_le' (s := S) ⟨hα, hK⟩)
  refine ⟨𝒮, hcomp, ⟨0, bot_le, h0.symm⟩, ⟨μ, le_rfl, hμ.symm⟩, ?_⟩
  rintro J K ⟨⟨α, hα, rfl⟩, ⟨β, hβ, rfl⟩, hlt, hno⟩
  let S : Set Ordinal.{u} := {γ : Ordinal.{u} | γ ≤ μ ∧ I α < I γ}
  let γ₀ : Ordinal.{u} := sInf S
  have hγ₀_mem : γ₀ ∈ S := csInf_mem ⟨β, hβ, hlt⟩
  have hIγ₀_eq : I γ₀ = I β :=
    (eq_or_lt_of_le (hmono (csInf_le' (s := S) ⟨hβ, hlt⟩))).resolve_right fun hlt' ↦
      hno (I γ₀) ⟨γ₀, hγ₀_mem.1, rfl⟩ ⟨hγ₀_mem.2, hlt'⟩
  rcases ordinal_zero_or_succ_or_limit γ₀ with h0' | ⟨⟨δ, hδEq⟩ | hlimγ⟩
  · have hlt0 := hγ₀_mem.2; rw [h0', h0] at hlt0; exact (not_lt_bot hlt0).elim
  · have hsucc_lt : δ < δ + 1 := Order.succ_eq_add_one δ ▸ Order.lt_succ δ
    have hδ_lt : δ < μ := lt_of_lt_of_le hsucc_lt (hδEq ▸ hγ₀_mem.1)
    have hIδ_le : I δ ≤ I α := by
      by_contra hnot
      have hltδ : I α < I δ := (le_total α δ).elim
        (fun h ↦ lt_of_le_of_ne (hmono h) fun hEq ↦ hnot hEq.symm.le)
        (fun h ↦ (hnot (hmono h)).elim)
      have hle_δ : γ₀ ≤ δ := csInf_le' (s := S) ⟨hδ_lt.le, hltδ⟩
      rw [hδEq] at hle_δ; exact hsucc_lt.not_ge hle_δ
    have hα_lt_δ1 : α < δ + 1 := by
      by_contra hnot; push Not at hnot
      have hlt_eq := hγ₀_mem.2; rw [hδEq] at hlt_eq; exact hlt_eq.not_ge (hmono hnot)
    rw [← hIγ₀_eq, hδEq, le_antisymm (hmono (Order.lt_add_one_iff.mp hα_lt_δ1)) hIδ_le]
    exact hcf δ hδ_lt
  · exfalso; apply hγ₀_mem.2.not_ge; rw [hlim γ₀ hγ₀_mem.1 hlimγ]
    refine sSup_le fun _ ⟨δ, hδ, hEq⟩ ↦ hEq ▸ ?_
    by_contra hnot
    have hltδ : I α < I δ := (le_total α δ).elim
      (fun h ↦ lt_of_le_of_ne (hmono h) fun hEq ↦ hnot hEq.symm.le)
      (fun h ↦ (hnot (hmono h)).elim)
    exact (not_le_of_gt hδ) (csInf_le' (s := S) ⟨hδ.le.trans hγ₀_mem.1, hltδ⟩)

/-- Every subbrace of a hypercentral skew left brace is hypercentral. -/
theorem IsHypercentral.subbrace (hA : IsHypercentral A) (S : Subbrace A) : IsHypercentral S := by
  obtain ⟨μ, I, hmono, h0, hμ, hcf, hlim⟩ := hA
  let J : Ordinal.{u} → Ideal S := fun α ↦ (I α).comap S.subtype
  refine ⟨μ, J, fun _ _ h _ hx ↦ hmono h hx, ?_, Ideal.ext fun x ↦ by simp [J, hμ], ?_, ?_⟩
  · ext x
    simp only [J, Ideal.mem_comap, Subbrace.subtype_apply, h0, Ideal.mem_bot, Subtype.ext_iff]; rfl
  · intro α hα; rw [Ideal.isCFactor_iff_idealCommutator_top_le]
    have hcom := (Ideal.isCFactor_iff_idealCommutator_top_le.mp (hcf α hα)).2
    refine ⟨fun _ hx ↦ hmono (Order.le_succ α) hx, ?_⟩
    rw [idealCommutator_le_iff, starSubgroup_le_iff, starSubgroup_le_iff, addCommSubgroup_le_iff]
    exact ⟨fun x hx y _ ↦ hcom (star_mem_idealCommutator_left hx (Ideal.mem_top y.1)),
      fun y _ x hx ↦ hcom (star_mem_idealCommutator_right hx (Ideal.mem_top y.1)),
      fun x hx y _ ↦ hcom (addComm_mem_idealCommutator hx (Ideal.mem_top y.1))⟩
  · intro o hoμ ho
    refine le_antisymm (fun x hx ↦ ?_)
      (sSup_le fun _ ⟨β, hβ, hEq⟩ ↦ hEq ▸ fun _ hx ↦ hmono hβ.le hx)
    have hx' : x.1 ∈ sSup {K : Ideal A | ∃ β < o, K = I β} := hlim o hoμ ho ▸ hx
    obtain ⟨β, hβ, hxβ⟩ := (mem_sSup_limit_ideal_iff hmono ho).mp hx'
    exact le_sSup (s := {K : Ideal S | ∃ β < o, K = J β}) ⟨β, hβ, rfl⟩ hxβ

/-- Surjective skew left brace homomorphisms preserve hypercentrality. -/
theorem IsHypercentral.of_surjective (hA : IsHypercentral A) (f : SkewLeftBraceHom A B)
    (hf : Function.Surjective f) : IsHypercentral B := by
  obtain ⟨μ, I, hmono, h0, hμ, hcf, hlim⟩ := hA
  let J : Ordinal.{u} → Ideal B := fun α ↦ (I α).map hf
  refine ⟨μ, J, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ h; rintro _ ⟨a, ha, rfl⟩; exact ⟨a, hmono h ha, rfl⟩
  · ext b; simp only [J, Ideal.mem_map, h0, Ideal.mem_bot]
    exact ⟨fun ⟨_, ha, hfa⟩ ↦ hfa ▸ ha ▸ f.map_zero, fun hb ↦ ⟨0, rfl, hb ▸ f.map_zero⟩⟩
  · rw [eq_top_iff]; intro b _; obtain ⟨a, rfl⟩ := hf b; exact ⟨a, hμ ▸ Ideal.mem_top a, rfl⟩
  · intro α hα; rw [Ideal.isCFactor_iff_idealCommutator_top_le]
    have hcom := (Ideal.isCFactor_iff_idealCommutator_top_le.mp (hcf α hα)).2
    have htop : (⊤ : Ideal A).map hf = ⊤ := eq_top_iff.mpr fun b _ ↦
      let ⟨a, ha⟩ := hf b; ⟨a, Ideal.mem_top a, ha⟩
    refine ⟨fun _ ⟨a, ha, hfa⟩ ↦ ⟨a, hmono (Order.le_succ α) ha, hfa⟩, ?_⟩
    rw [← htop, ← map_idealCommutator hf]; rintro _ ⟨a, ha, rfl⟩; exact ⟨a, hcom ha, rfl⟩
  · intro o hoμ ho
    refine le_antisymm ?_ (sSup_le fun _ ⟨β, hβ, hEq⟩ ↦ hEq ▸ fun _ ⟨a, ha, hfa⟩ ↦
      ⟨a, hmono hβ.le ha, hfa⟩)
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨β, hβ, haβ⟩ := (mem_sSup_limit_ideal_iff hmono ho).mp (hlim o hoμ ho ▸ ha)
    exact le_sSup (s := {K : Ideal B | ∃ β < o, K = J β}) ⟨β, hβ, rfl⟩ ⟨a, haβ, rfl⟩

/-- Every quotient of a hypercentral skew left brace is hypercentral. -/
theorem IsHypercentral.quotient (hA : IsHypercentral A) (I : Ideal A) :
    IsHypercentral (A ⧸ I.toAddSubgroup) :=
  hA.of_surjective (Ideal.Quotient.mk I) (Ideal.Quotient.mk_surjective I)

end OrdinalUniverse

end NilpotencyClasses

/-! ### 3. Restricted Direct Product of Skew Left Braces -/

section RestrictedDirectProduct

/-- The **restricted direct product** subbrace `finitelySupportedPi K` of `∀ i, K i`. -/
def finitelySupportedPi {ι : Type*} (K : ι → Type*) [∀ i, SkewLeftBrace (K i)] :
    Subbrace (∀ i, K i) where
  carrier := {f : ∀ i, K i | {i : ι | f i ≠ 0}.Finite}
  zero_mem' := by simp
  add_mem' {a b} ha hb := (ha.union hb).subset fun i hi ↦ by
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact hi (by simp [hnot.1, hnot.2])
  neg_mem' {a} ha := by simpa using ha
  mul_mem' {a b} ha hb := (ha.union hb).subset fun i hi ↦ by
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact hi (by simp [hnot.1, hnot.2])
  inv_mem' {a} ha := ha.subset fun i hi ha0 ↦ hi (by
    change (a i)⁻¹ = 0; rw [ha0, ← one_eq_zero, inv_one, one_eq_zero])

theorem finitelySupportedPi_def {ι : Type*} (K : ι → Type*) [∀ i, SkewLeftBrace (K i)] :
    (finitelySupportedPi K : Set (∀ i, K i)) =
      {f : ∀ i, K i | {i : ι | f i ≠ 0}.Finite} := by rfl

@[simp, grind =]
theorem mem_finitelySupportedPi_iff {ι : Type*} {K : ι → Type*}
    [∀ i, SkewLeftBrace (K i)] {f : ∀ i, K i} :
    f ∈ finitelySupportedPi K ↔ {i : ι | f i ≠ 0}.Finite := Iff.rfl

/-- Restricted direct products of locally centrally nilpotent skew left braces are locally
centrally nilpotent. -/
theorem isLocallyCentrallyNilpotent_finitelySupportedPi {ι : Type*} {K : ι → Type*}
    [∀ i, SkewLeftBrace (K i)] (hK : ∀ i, IsLocallyCentrallyNilpotent (K i)) :
    IsLocallyCentrallyNilpotent (finitelySupportedPi K) := by
  classical
  intro S hS; obtain ⟨s, rfl⟩ := isFGSubbrace_iff.mp hS
  let I : Set ι := ⋃ f ∈ (s : Set (finitelySupportedPi K)), {i : ι | f.1 i ≠ 0}
  have : Finite I := (s.finite_toSet.biUnion fun f _ ↦ f.2).to_subtype
  have hsupp : ∀ g ∈ Subbrace.closure (s : Set (finitelySupportedPi K)),
      {i : ι | g.1 i ≠ 0} ⊆ I := by
    let T : Subbrace (finitelySupportedPi K) :=
      { carrier := {g | {i : ι | g.1 i ≠ 0} ⊆ I}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb i hi ↦ by
          by_contra hnot
          exact hi (by simp [by_contra fun h ↦ hnot (ha h), by_contra fun h ↦ hnot (hb h)])
        neg_mem' := fun {a} ha i hi ↦ ha (by simpa using hi)
        mul_mem' := fun {a b} ha hb i hi ↦ by
          by_contra hnot
          exact hi (by simp [by_contra fun h ↦ hnot (ha h), by_contra fun h ↦ hnot (hb h)])
        inv_mem' := fun {a} ha i hi ↦ ha fun ha0 ↦ hi (by
          change (a.1 i)⁻¹ = 0; rw [ha0, ← one_eq_zero, inv_one, one_eq_zero]) }
    exact Subbrace.closure_le (S := T).mpr fun f hf i hi ↦ Set.mem_biUnion hf hi
  let ev : ∀ j : I, SkewLeftBraceHom (finitelySupportedPi K) (K j.1) :=
    fun j ↦ (SkewLeftBraceHom.proj K j.1).comp (finitelySupportedPi K).subtype
  let H : ∀ j : I, Subbrace (K j.1) :=
    fun j ↦ Subbrace.closure ((s.image (ev j) : Finset (K j.1)) : Set (K j.1))
  have : ∀ j : I, IsCentrallyNilpotent (H j) := fun j ↦
    hK j.1 (H j) (isFGSubbrace_iff.mpr ⟨_, rfl⟩)
  let φ : SkewLeftBraceHom (Subbrace.closure (s : Set (finitelySupportedPi K)))
      (∀ j : I, H j) :=
    { toFun := fun g j ↦ ⟨ev j g.1, by
        have hm : ev j g.1 ∈
            (Subbrace.closure (s : Set (finitelySupportedPi K))).map (ev j) :=
          ⟨g.1, g.2, rfl⟩
        rw [map_subbrace_closure] at hm; simpa [H, Finset.coe_image] using hm⟩
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    apply Subtype.ext; apply Subtype.ext; ext i
    by_cases hi : i ∈ I
    · exact congrArg Subtype.val (congrFun hab ⟨i, hi⟩)
    · exact (by_contra fun h ↦ hi (hsupp a.1 a.2 h) : a.1.1 i = 0).trans
        (by_contra fun h ↦ hi (hsupp b.1 b.2 h) : b.1.1 i = 0).symm
  let ψ : SkewLeftBraceHom (Subbrace.closure (s : Set (finitelySupportedPi K))) φ.range :=
    { toFun := fun g ↦ ⟨φ g, (SkewLeftBraceHom.mem_range φ).mpr ⟨g, rfl⟩⟩
      map_zero' := Subtype.ext φ.map_zero, map_add' := fun x y ↦ Subtype.ext (φ.map_add x y)
      map_one' := Subtype.ext φ.map_one, map_mul' := fun x y ↦ Subtype.ext (φ.map_mul x y) }
  let e := SkewLeftBraceEquiv.ofBijective ψ
    ⟨fun x y hxy ↦ hφ_inj (congrArg Subtype.val hxy : φ x = φ y),
     fun ⟨_, hb⟩ ↦ let ⟨g, hg⟩ := (SkewLeftBraceHom.mem_range φ).mp hb; ⟨g, Subtype.ext hg⟩⟩
  have : IsCentrallyNilpotent (∀ j : I, H j) := instIsCentrallyNilpotentPi
  exact (isCentrallyNilpotent_congr e).mpr (instIsCentrallyNilpotentSubtype φ.range)

end RestrictedDirectProduct

end Papers.arxiv_2310_07474
