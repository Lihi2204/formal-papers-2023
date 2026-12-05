module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangying Chen, "An Axiomatization of
   Matroids and Oriented Matroids as Conditional Independence Models", arXiv:2303.06668,
   https://arxiv.org/abs/2303.06668, DOI: https://doi.org/10.1137/23m1558653. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06668.CIStructure

/-!
# Non-Existence of Finite Forbidden Minors for Matroid CI-Structures

This module formalizes the excluded-minor theorem at the end of Section 2 of Chen
(`arXiv:2303.06668`), proving that the minor-closed class of matroid CI-structures cannot be
characterized by any finite family of forbidden minors.

## Main declarations

- `Papers.«arxiv-2303.06668».CIStructure.reindexGround`,
  `Papers.«arxiv-2303.06668».CIStructure.IsIso`,
  `Papers.«arxiv-2303.06668».CIStructure.HasIsoMinor`: ground-set transport, isomorphism, minors.
- `Papers.«arxiv-2303.06668».unifCapCI`, `Papers.«arxiv-2303.06668».isSemiGraphoid_unifCapCI`,
  `Papers.«arxiv-2303.06668».not_satisfiesMCI_unifCapCI`,
  `Papers.«arxiv-2303.06668».isMatroidCI_delete_unifCapCI`,
  `Papers.«arxiv-2303.06668».isMatroidCI_contract_unifCapCI`,
  `Papers.«arxiv-2303.06668».isMatroidCI_proper_minor_unifCapCI`,
  `Papers.«arxiv-2303.06668».not_finite_forbidden_minors_matroidCI`:
  the family `ℋ_m := [[U_{1,m}]] ∩ [[U_{m-1,m}]]` (`m ≥ 3`) and the Section 2 Theorem.
- `Papers.«arxiv-2303.06668».erratum_verbatim_Gm_not_semiGraphoid`,
  `Papers.«arxiv-2303.06668».erratum_sumOfRanks_Gm_contract_not_matroidCI`:
  counterexamples on `m = 4` certifying both errata in line 214.

## Source correspondence

- `matroidci.tex`, Section 2 (lines 210–215): `unifCapCI`,
  `not_finite_forbidden_minors_matroidCI`, `erratum_verbatim_Gm_not_semiGraphoid`,
  `erratum_sumOfRanks_Gm_contract_not_matroidCI`.

## Formalization notes

In `matroidci.tex` line 214 (`arXiv:2303.06668`), `𝒢_m` fails
`(SG)` (`erratum_verbatim_Gm_not_semiGraphoid`) and `𝒢̃_m` fails minor-minimality at `m = 4`
(`erratum_sumOfRanks_Gm_contract_not_matroidCI`).
-/

@[expose] public section

open Set Matroid

namespace Papers.arxiv_2303_06668

section Isomorphism

variable {α β γ : Type*}

/-- Transports `𝒢 : CIStructure α` along `f : 𝒢.ground ≃ β` onto `Set.univ : Set β`. -/
def CIStructure.reindexGround (𝒢 : CIStructure α) (f : 𝒢.ground ≃ β) : CIStructure β where
  ground := Set.univ
  carrier := {s ∈ ciStatements Set.univ |
    ∀ b₁ b₂ : β, s.pair = s(b₁, b₂) →
      𝒢.Indep (f.symm b₁).1 (f.symm b₂).1 (Subtype.val '' (f.symm '' s.cond))}
  subset_ciStatements _ hs := hs.1

@[simp] lemma CIStructure.reindexGround_ground (𝒢 : CIStructure α) (f : 𝒢.ground ≃ β) :
    (𝒢.reindexGround f).ground = Set.univ := rfl

@[simp] lemma CIStructure.reindexGround_indep_iff (𝒢 : CIStructure α) (f : 𝒢.ground ≃ β)
    (b₁ b₂ : β) (K : Set β) :
    (𝒢.reindexGround f).Indep b₁ b₂ K ↔
      CIStatement.mkStmt b₁ b₂ K ∈ ciStatements Set.univ ∧
        𝒢.Indep (f.symm b₁).1 (f.symm b₂).1 (Subtype.val '' (f.symm '' K)) := by
  rw [CIStructure.indep_def]
  simp only [CIStructure.reindexGround, mem_ofPred_eq, CIStatement.mkStmt_pair,
    CIStatement.mkStmt_cond]
  refine ⟨fun ⟨hs, h⟩ ↦ ⟨hs, h b₁ b₂ rfl⟩, fun ⟨hs, h⟩ ↦ ⟨hs, fun c₁ c₂ hp ↦ ?_⟩⟩
  rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact (𝒢.indep_comm _ _ _).mp h

/-- Two CI-structures are isomorphic if a ground-set bijection preserves independence. -/
def CIStructure.IsIso (𝒢₁ : CIStructure α) (𝒢₂ : CIStructure β) : Prop :=
  ∃ e : 𝒢₁.ground ≃ 𝒢₂.ground, ∀ (i j : 𝒢₁.ground) (K : Set 𝒢₁.ground),
    𝒢₁.Indep i.1 j.1 (Subtype.val '' K) ↔ 𝒢₂.Indep (e i).1 (e j).1 (Subtype.val '' (e '' K))

@[refl] lemma CIStructure.isIso_refl (𝒢 : CIStructure α) : 𝒢.IsIso 𝒢 :=
  ⟨Equiv.refl _, fun _ _ _ ↦ by simp⟩

@[symm] lemma CIStructure.IsIso.symm {𝒢₁ : CIStructure α} {𝒢₂ : CIStructure β}
    (h : 𝒢₁.IsIso 𝒢₂) : 𝒢₂.IsIso 𝒢₁ := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun i j K ↦ by
    simpa [image_image] using (he (e.symm i) (e.symm j) (e.symm '' K)).symm⟩

@[trans] lemma CIStructure.IsIso.trans {𝒢₁ : CIStructure α} {𝒢₂ : CIStructure β}
    {𝒢₃ : CIStructure γ} (h₁ : 𝒢₁.IsIso 𝒢₂) (h₂ : 𝒢₂.IsIso 𝒢₃) : 𝒢₁.IsIso 𝒢₃ := by
  obtain ⟨e₁, he₁⟩ := h₁; obtain ⟨e₂, he₂⟩ := h₂
  exact ⟨e₁.trans e₂, fun i j K ↦
    (he₁ i j K).trans (by simpa [image_image] using he₂ (e₁ i) (e₁ j) (e₁ '' K))⟩

/-- Isomorphic CI-structures have the same ground-set `ncard`. -/
lemma CIStructure.IsIso.ncard_ground_eq {𝒢₁ : CIStructure α} {𝒢₂ : CIStructure β}
    (h : 𝒢₁.IsIso 𝒢₂) : 𝒢₁.ground.ncard = 𝒢₂.ground.ncard := by
  obtain ⟨e, _⟩ := h
  rw [ncard_def, ncard_def, ← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq, ENat.card_congr e]

/-- Reindexing `𝒢` onto `Set.univ` along `f : 𝒢.ground ≃ β` yields an isomorphic CI-structure. -/
lemma CIStructure.isIso_reindexGround (𝒢 : CIStructure α) (f : 𝒢.ground ≃ β) :
    𝒢.IsIso (𝒢.reindexGround f) := by
  let e : 𝒢.ground ≃ (𝒢.reindexGround f).ground := f.trans (Equiv.Set.univ β).symm
  refine ⟨e, fun i j K ↦ ?_⟩
  rw [CIStructure.reindexGround_indep_iff]
  have he_val : ∀ z : 𝒢.ground, (e z).1 = f z := fun _ ↦ rfl
  have he_set : f.symm '' (Subtype.val '' (e '' K)) = K := by
    ext x; constructor
    · rintro ⟨_, ⟨_, ⟨k, hkK, rfl⟩, rfl⟩, hEq⟩
      rw [he_val, f.symm_apply_apply] at hEq; exact hEq ▸ hkK
    · intro hxK; exact ⟨f x, ⟨e x, ⟨x, hxK, rfl⟩, rfl⟩, f.symm_apply_apply x⟩
  rw [he_val, he_val, f.symm_apply_apply, f.symm_apply_apply, he_set]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  have hm := mem_ciStatements_mkStmt_iff.mp h.mem_ciStatements
  refine mem_ciStatements_mkStmt_iff.mpr
    ⟨fun hEq ↦ hm.1 (congr_arg Subtype.val (f.injective hEq)), mem_univ _, mem_univ _,
      subset_univ _, ?_, ?_⟩
  · rintro ⟨_, ⟨k, hkK, rfl⟩, hEq⟩
    exact hm.2.2.2.2.1 ⟨k, hkK, congr_arg Subtype.val (f.injective hEq)⟩
  · rintro ⟨_, ⟨k, hkK, rfl⟩, hEq⟩
    exact hm.2.2.2.2.2 ⟨k, hkK, congr_arg Subtype.val (f.injective hEq)⟩

private lemma CIStructure.IsIso.isMatroidCI_imp {𝒢 : CIStructure α} {ℋ : CIStructure β}
    (h : 𝒢.IsIso ℋ) (hCI : 𝒢.IsMatroidCI) : ℋ.IsMatroidCI := by
  obtain ⟨e, he⟩ := h; obtain ⟨hSG, hMCI⟩ := hCI
  rw [CIStructure.isMatroidCI_def, CIStructure.satisfiesMCI_iff_or]
  rw [CIStructure.satisfiesMCI_iff_or] at hMCI
  have hpull : ∀ {S : Set β}, S ⊆ ℋ.ground →
      Subtype.val '' (e '' {x : 𝒢.ground | (e x).1 ∈ S}) = S := fun {S} hS ↦ by
    ext b; constructor
    · rintro ⟨_, ⟨_, hx, rfl⟩, rfl⟩; exact hx
    · intro hb
      exact ⟨⟨b, hS hb⟩, ⟨e.symm ⟨b, hS hb⟩, by simp [hb], e.apply_symm_apply ⟨b, hS hb⟩⟩, rfl⟩
  have hne : ∀ {x y : β} (hx : x ∈ ℋ.ground) (hy : y ∈ ℋ.ground), x ≠ y →
      (e.symm ⟨x, hx⟩).1 ≠ (e.symm ⟨y, hy⟩).1 := fun hx hy hxy hEq ↦
    hxy (by simpa using congr_arg (fun z ↦ (e z).1) (Subtype.ext hEq))
  have hnot : ∀ {x : β} {S : Set β} (hx : x ∈ ℋ.ground), x ∉ S →
      (e.symm ⟨x, hx⟩).1 ∉ Subtype.val '' {z : 𝒢.ground | (e z).1 ∈ S} :=
    fun hx hxS ⟨z, hz, hEq⟩ ↦ hxS (by simpa [Subtype.ext hEq] using hz)
  refine ⟨fun i j l K hij hil hjl hi hj hl hK hiK hjK hlK h1 h2 ↦ ?_,
    fun i j l K L hij hil hjl hi hj hl hK hL hKL hiK hjK hlK hiL hjL hlL ↦ ?_⟩
  · let i' := e.symm ⟨i, hi⟩; let j' := e.symm ⟨j, hj⟩; let l' := e.symm ⟨l, hl⟩
    let K' : Set 𝒢.ground := {x | (e x).1 ∈ K}
    have hi_eq : (e i').1 = i := congr_arg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
    have hj_eq : (e j').1 = j := congr_arg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
    have hl_eq : (e l').1 = l := congr_arg Subtype.val (e.apply_symm_apply ⟨l, hl⟩)
    have hres := hSG (hne hi hj hij) (hne hi hl hil) (hne hj hl hjl) i'.2 j'.2 l'.2
      (by rintro _ ⟨x, _, rfl⟩; exact x.2) (hnot hi hiK) (hnot hj hjK) (hnot hl hlK)
      (by rwa [he i' j' K', hi_eq, hj_eq, hpull hK])
      (by rwa [← image_insert_eq, he i' l' (insert j' K'), image_insert_eq, image_insert_eq,
        hi_eq, hl_eq, hj_eq, hpull hK])
    exact ⟨by rw [← hi_eq, ← hl_eq, ← hpull hK, ← he i' l' K']; exact hres.1,
      by rw [← hi_eq, ← hj_eq, ← hpull hK, ← hl_eq, ← image_insert_eq, ← image_insert_eq,
        ← he i' j' (insert l' K'), image_insert_eq]; exact hres.2⟩
  · let i' := e.symm ⟨i, hi⟩; let j' := e.symm ⟨j, hj⟩; let l' := e.symm ⟨l, hl⟩
    let K' : Set 𝒢.ground := {x | (e x).1 ∈ K}; let L' : Set 𝒢.ground := {x | (e x).1 ∈ L}
    have hi_eq : (e i').1 = i := congr_arg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
    have hj_eq : (e j').1 = j := congr_arg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
    have hl_eq : (e l').1 = l := congr_arg Subtype.val (e.apply_symm_apply ⟨l, hl⟩)
    have hKL' : Disjoint (Subtype.val '' K') (Subtype.val '' L') := by
      refine disjoint_left.mpr ?_
      rintro _ ⟨x, hxK, rfl⟩ ⟨y, hyL, hEq⟩
      exact disjoint_left.mp hKL hxK (Subtype.ext hEq ▸ hyL)
    rcases hMCI (hne hi hj hij) (hne hi hl hil) (hne hj hl hjl) i'.2 j'.2 l'.2
      (by rintro _ ⟨x, _, rfl⟩; exact x.2) (by rintro _ ⟨x, _, rfl⟩; exact x.2) hKL'
      (hnot hi hiK) (hnot hj hjK) (hnot hl hlK)
      (hnot hi hiL) (hnot hj hjL) (hnot hl hlL) with h | h
    · exact Or.inl (by rwa [he i' j' K', hi_eq, hj_eq, hpull hK] at h)
    · refine Or.inr ?_
      rw [← image_union, ← image_insert_eq, he i' l' (insert j' (K' ∪ L')), image_insert_eq,
        image_insert_eq, image_union, image_union, hi_eq, hl_eq, hj_eq, hpull hK, hpull hL] at h
      exact h

/-- `IsMatroidCI` is invariant under CI-structure isomorphism. -/
theorem CIStructure.IsIso.isMatroidCI_iff {𝒢₁ : CIStructure α} {𝒢₂ : CIStructure β}
    (h : 𝒢₁.IsIso 𝒢₂) : 𝒢₁.IsMatroidCI ↔ 𝒢₂.IsMatroidCI :=
  ⟨h.isMatroidCI_imp, h.symm.isMatroidCI_imp⟩

/-- `𝒢` contains an isomorphic copy of `ℋ` as a minor. -/
def CIStructure.HasIsoMinor (𝒢 : CIStructure α) (ℋ : CIStructure β) : Prop :=
  ∃ 𝒢' : CIStructure α, 𝒢'.IsMinor 𝒢 ∧ 𝒢'.IsIso ℋ

end Isomorphism

section UnifCapFamily

/-- Conditional independence in `matroidCI (Matroid.unif k m)` for `1 ≤ k`. -/
lemma matroidCI_unif_indep_iff {k m : ℕ} (hk : 1 ≤ k) (i j : Fin m) (K : Set (Fin m)) :
    (matroidCI (Matroid.unif k m)).Indep i j K ↔
      CIStatement.mkStmt i j K ∈ ciStatements Set.univ ∧ K.ncard ≠ k - 1 := by
  rw [matroidCI_indep_iff, unif_ground]
  refine and_congr_right fun hs ↦ ?_
  obtain ⟨hij, -, -, -, hiK, hjK⟩ := mem_ciStatements_mkStmt_iff.mp hs
  have hc2 : (insert j K).ncard = K.ncard + 1 := ncard_insert_of_notMem hjK K.toFinite
  have hc3 : (insert i (insert j K)).ncard = K.ncard + 2 := by
    rw [ncard_insert_of_notMem (by simp [hij, hiK]) (K.toFinite.insert j), hc2]
  simp only [unif_rk_eq, ncard_insert_of_notMem hiK K.toFinite, hc2, hc3]; omega

/-- The non-matroid semigraphoid `ℋ_m := [[U_{1,m}]] ∩ [[U_{m-1,m}]]` on `Fin m`. -/
noncomputable def unifCapCI (m : ℕ) : CIStructure (Fin m) :=
  ⟨Set.univ, (matroidCI (Matroid.unif 1 m)).carrier ∩ (matroidCI (Matroid.unif (m - 1) m)).carrier,
    inter_subset_left.trans (matroidCI _).subset_ciStatements⟩

@[simp] lemma unifCapCI_ground (m : ℕ) : (unifCapCI m).ground = Set.univ := rfl

@[simp] lemma unifCapCI_indep_iff (m : ℕ) (i j : Fin m) (K : Set (Fin m)) :
    (unifCapCI m).Indep i j K ↔ (matroidCI (Matroid.unif 1 m)).Indep i j K ∧
      (matroidCI (Matroid.unif (m - 1) m)).Indep i j K := Iff.rfl

/-- Explicit cardinality characterization of `(unifCapCI m).Indep` for `3 ≤ m`. -/
lemma unifCapCI_indep_iff_ncard {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) (K : Set (Fin m)) :
    (unifCapCI m).Indep i j K ↔
      CIStatement.mkStmt i j K ∈ ciStatements Set.univ ∧ K.ncard ≠ 0 ∧ K.ncard ≠ m - 2 := by
  rw [unifCapCI_indep_iff, matroidCI_unif_indep_iff (le_refl 1),
    matroidCI_unif_indep_iff (by omega : 1 ≤ m - 1), Nat.sub_self, show m - 1 - 1 = m - 2 by omega]
  tauto

/-- For every `m`, `unifCapCI m` satisfies the semigraphoid axiom `(SG)`. -/
theorem isSemiGraphoid_unifCapCI (m : ℕ) : (unifCapCI m).IsSemiGraphoid :=
  fun _ _ _ _ hij hil hjl hi hj hl hK hiK hjK hlK h1 h2 ↦
    let hA := isSemiGraphoid_matroidCI (unif 1 m) hij hil hjl hi hj hl hK hiK hjK hlK h1.1 h2.1
    let hB := isSemiGraphoid_matroidCI (unif (m - 1) m)
      hij hil hjl hi hj hl hK hiK hjK hlK h1.2 h2.2
    ⟨⟨hA.1, hB.1⟩, ⟨hA.2, hB.2⟩⟩

/-- For `3 ≤ m`, `unifCapCI m` violates the matroid conditional independence axiom `(MCI)`. -/
theorem not_satisfiesMCI_unifCapCI {m : ℕ} (hm : 3 ≤ m) : ¬ (unifCapCI m).SatisfiesMCI := by
  intro hMCI
  let i : Fin m := ⟨0, by omega⟩; let j : Fin m := ⟨1, by omega⟩; let l : Fin m := ⟨2, by omega⟩
  have hij : i ≠ j := (by simp [i, j]); have hil : i ≠ l := (by simp [i, l])
  have hjl : j ≠ l := (by simp [j, l]); let L : Set (Fin m) := Set.univ \ {i, j, l}
  have hdep : (unifCapCI m).Dep i j ∅ := by
    rw [CIStructure.dep_iff, unifCapCI_ground, unifCapCI_indep_iff_ncard hm, ncard_empty]
    exact ⟨mem_ciStatements_mkStmt_iff.mpr ⟨hij, mem_univ _, mem_univ _, empty_subset _,
      notMem_empty _, notMem_empty _⟩, fun h ↦ h.2.1 rfl⟩
  have hind := hMCI hij hil hjl (mem_univ _) (mem_univ _) (mem_univ _)
    (empty_subset _) (subset_univ _) disjoint_bot_left (notMem_empty _) (notMem_empty _)
    (notMem_empty _) (fun h : i ∈ L ↦ h.2 (Or.inl rfl))
    (fun h : j ∈ L ↦ h.2 (Or.inr (Or.inl rfl))) (fun h : l ∈ L ↦ h.2 (Or.inr (Or.inr rfl))) hdep
  have hset : insert j ((∅ : Set (Fin m)) ∪ L) = Set.univ \ {i, l} := by
    ext x; simp only [empty_union, L, mem_insert_iff, mem_sdiff, mem_univ, mem_singleton_iff,
      not_or, true_and]
    exact ⟨fun h ↦ h.elim (fun hEq ↦ hEq ▸ ⟨hij.symm, hjl⟩) fun hx ↦ ⟨hx.1, hx.2.2⟩,
      fun ⟨hxi, hxl⟩ ↦ (eq_or_ne x j).elim Or.inl fun hxj ↦ Or.inr ⟨hxi, hxj, hxl⟩⟩
  rw [hset, unifCapCI_indep_iff_ncard hm] at hind
  have hsum := ncard_sdiff_add_ncard_of_subset (subset_univ ({i, l} : Set (Fin m))) finite_univ
  rw [ncard_pair hil, show (Set.univ : Set (Fin m)).ncard = m by simp] at hsum
  exact hind.2.2 (by omega)

/-- For `3 ≤ m`, `unifCapCI m` is not a matroid CI-structure. -/
theorem not_isMatroidCI_unifCapCI {m : ℕ} (hm : 3 ≤ m) : ¬ (unifCapCI m).IsMatroidCI :=
  fun h ↦ not_satisfiesMCI_unifCapCI hm h.2

/-- Deleting any nonempty subset `A` from `unifCapCI m` (`3 ≤ m`) yields
`matroidCI ((Matroid.unif 1 m) ＼ A)`. -/
theorem delete_unifCapCI_of_nonempty {m : ℕ} (hm : 3 ≤ m) {A : Set (Fin m)} (hA : A.Nonempty) :
    (unifCapCI m).delete A = matroidCI ((Matroid.unif 1 m) ＼ A) := by
  obtain ⟨e, heA⟩ := hA; rw [matroidCI_delete]
  refine CIStructure.ext_indep rfl fun i j K ↦ ?_
  rw [CIStructure.delete_indep_iff, CIStructure.delete_indep_iff, unifCapCI_ground,
    matroidCI_ground, unif_ground, unifCapCI_indep_iff_ncard hm,
    matroidCI_unif_indep_iff (le_refl 1), Nat.sub_self]
  refine ⟨fun ⟨⟨hs, h0, _⟩, hdel⟩ ↦ ⟨⟨hs, h0⟩, hdel⟩,
    fun ⟨⟨hs, h0⟩, hdel⟩ ↦ ⟨⟨hs, h0, ?_⟩, hdel⟩⟩
  obtain ⟨hij, hi, hj, hK, hiK, hjK⟩ := mem_ciStatements_mkStmt_iff.mp hdel
  have hle := ncard_le_ncard ((insert_subset hi (insert_subset hj hK)).trans
    (sdiff_subset_sdiff Subset.rfl (singleton_subset_iff.mpr heA))) finite_univ.sdiff
  have hc1 : (insert i (insert j K)).ncard = K.ncard + 2 := by
    rw [ncard_insert_of_notMem (by simp [hij, hiK]) (K.toFinite.insert j),
      ncard_insert_of_notMem hjK K.toFinite]
  have hsum := ncard_sdiff_add_ncard_of_subset (subset_univ ({e} : Set (Fin m))) finite_univ
  rw [ncard_singleton, show (Set.univ : Set (Fin m)).ncard = m by simp] at hsum; omega

/-- Contracting any nonempty subset `A` from `unifCapCI m` (`3 ≤ m`) yields
`matroidCI ((Matroid.unif (m - 1) m) ／ A)`. -/
theorem contract_unifCapCI_of_nonempty {m : ℕ} (hm : 3 ≤ m) {A : Set (Fin m)} (hA : A.Nonempty) :
    (unifCapCI m).contract A = matroidCI ((Matroid.unif (m - 1) m) ／ A) := by
  obtain ⟨e, heA⟩ := hA; rw [matroidCI_contract]
  refine CIStructure.ext_indep rfl fun i j K ↦ ?_
  rw [CIStructure.contract_indep_iff, CIStructure.contract_indep_iff, unifCapCI_ground,
    matroidCI_ground, unif_ground, unifCapCI_indep_iff_ncard hm,
    matroidCI_unif_indep_iff (by omega : 1 ≤ m - 1), show m - 1 - 1 = m - 2 by omega]
  exact ⟨fun ⟨hs, hs', _, h2⟩ ↦ ⟨hs, hs', h2⟩, fun ⟨hs, hs', h2⟩ ↦ ⟨hs, hs',
    ((ncard_pos (K ∪ (A ∩ Set.univ)).toFinite).mpr ⟨e, Or.inr ⟨heA, trivial⟩⟩).ne', h2⟩⟩

/-- Equivalence `(Set.univ \ {e} : Set (Fin m)) ≃ Fin (m - 1)` induced by `finSuccAboveEquiv`. -/
def finComplSingletonEquiv {m : ℕ} (hm : 1 ≤ m) (e : Fin m) :
    (Set.univ \ {e} : Set (Fin m)) ≃ Fin (m - 1) :=
  let h1 : m - 1 + 1 = m := by omega
  let e' : Fin (m - 1 + 1) := Fin.cast h1.symm e
  { toFun := fun x ↦ (finSuccAboveEquiv e').symm ⟨Fin.cast h1.symm x.1,
      fun h ↦ x.2.2 (Fin.ext (by simpa [e'] using congr_arg Fin.val h))⟩
    invFun := fun y ↦ ⟨Fin.cast h1 (finSuccAboveEquiv e' y).1, mem_univ _,
      fun h ↦ (finSuccAboveEquiv e' y).2 (Fin.ext (by simpa [e'] using congr_arg Fin.val h))⟩
    left_inv := fun x ↦ by
      ext1; simp only [e', Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_eq_self]
    right_inv := fun y ↦ by
      have hsub : (⟨Fin.cast h1.symm (Fin.cast h1 (finSuccAboveEquiv e' y).1),
          fun h ↦ (finSuccAboveEquiv e' y).2 (Fin.ext (by simpa [e'] using congr_arg Fin.val h))⟩ :
          {z : Fin (m - 1 + 1) // z ≠ e'}) = finSuccAboveEquiv e' y := by ext1; simp
      exact (congr_arg (finSuccAboveEquiv e').symm hsub).trans
        ((finSuccAboveEquiv e').symm_apply_apply y) }

private lemma pullback_mem_ciStatements_sdiff {m : ℕ} (e : Fin m) {β : Type*}
    (f : (Set.univ \ {e} : Set (Fin m)) ≃ β) {b₁ b₂ : β} {K : Set β}
    (hs : CIStatement.mkStmt b₁ b₂ K ∈ ciStatements Set.univ) :
    CIStatement.mkStmt (f.symm b₁).1 (f.symm b₂).1 (Subtype.val '' (f.symm '' K)) ∈
      ciStatements (Set.univ \ {e}) := by
  obtain ⟨hb, -, -, -, hb₁K, hb₂K⟩ := mem_ciStatements_mkStmt_iff.mp hs
  exact mem_ciStatements_mkStmt_iff.mpr
    ⟨fun hEq ↦ hb (f.symm.injective (Subtype.ext hEq)), (f.symm b₁).2, (f.symm b₂).2,
      by rintro _ ⟨x, _, rfl⟩; exact x.2,
      fun ⟨_, ⟨k, hk, rfl⟩, hEq⟩ ↦ hb₁K (f.symm.injective (Subtype.ext hEq.symm) ▸ hk),
      fun ⟨_, ⟨k, hk, rfl⟩, hEq⟩ ↦ hb₂K (f.symm.injective (Subtype.ext hEq.symm) ▸ hk)⟩

/-- Transporting `(unifCapCI m).delete {e}` (`3 ≤ m`) yields
`matroidCI (Matroid.unif 1 (m - 1))`. -/
theorem reindex_delete_unifCapCI {m : ℕ} (hm : 3 ≤ m) (e : Fin m) :
    ((unifCapCI m).delete {e}).reindexGround (finComplSingletonEquiv (by omega) e) =
      matroidCI (Matroid.unif 1 (m - 1)) := by
  let f : (Set.univ \ {e} : Set (Fin m)) ≃ Fin (m - 1) := finComplSingletonEquiv (by omega) e
  refine CIStructure.ext_indep rfl fun b₁ b₂ K ↦ ?_
  refine (CIStructure.reindexGround_indep_iff ((unifCapCI m).delete {e}) f b₁ b₂ K).trans ?_
  let a₁ : Fin m := (f.symm b₁).1; let a₂ : Fin m := (f.symm b₂).1
  let K' : Set (Fin m) := Subtype.val '' (f.symm '' K)
  change (CIStatement.mkStmt b₁ b₂ K ∈ ciStatements Set.univ ∧
      ((unifCapCI m).delete {e}).Indep a₁ a₂ K') ↔ _
  have hcard : K'.ncard = K.ncard := by
    dsimp [K']; rw [ncard_image_of_injective _ Subtype.val_injective,
      ncard_image_of_injective _ f.symm.injective]
  rw [delete_unifCapCI_of_nonempty hm (singleton_nonempty e), matroidCI_delete,
    CIStructure.delete_indep_iff, matroidCI_unif_indep_iff (le_refl 1),
    matroidCI_unif_indep_iff (le_refl 1), hcard]
  refine ⟨fun ⟨hs, ⟨_, h0⟩, _⟩ ↦ ⟨hs, h0⟩, fun ⟨hs, h0⟩ ↦ ⟨hs, ?_⟩⟩
  have hdel := pullback_mem_ciStatements_sdiff e f hs
  exact ⟨⟨ciStatements_mono sdiff_subset hdel, h0⟩, hdel⟩

/-- Single-element deletion from `unifCapCI m` (`3 ≤ m`) produces a matroid CI-structure. -/
theorem isMatroidCI_delete_unifCapCI {m : ℕ} (hm : 3 ≤ m) (e : Fin m) :
    ((unifCapCI m).delete {e}).IsMatroidCI := by
  rw [delete_unifCapCI_of_nonempty hm (singleton_nonempty e)]; exact matroidCI_isMatroidCI _

/-- Transporting `(unifCapCI m).contract {e}` (`3 ≤ m`) yields
`matroidCI (Matroid.unif (m - 2) (m - 1))` (which is `matroidCI (Matroid.unif 1 2)` at `m = 3`). -/
theorem reindex_contract_unifCapCI {m : ℕ} (hm : 3 ≤ m) (e : Fin m) :
    ((unifCapCI m).contract {e}).reindexGround (finComplSingletonEquiv (by omega) e) =
      matroidCI (Matroid.unif (m - 2) (m - 1)) := by
  let f : (Set.univ \ {e} : Set (Fin m)) ≃ Fin (m - 1) := finComplSingletonEquiv (by omega) e
  refine CIStructure.ext_indep rfl fun b₁ b₂ K ↦ ?_
  refine (CIStructure.reindexGround_indep_iff ((unifCapCI m).contract {e}) f b₁ b₂ K).trans ?_
  let a₁ : Fin m := (f.symm b₁).1; let a₂ : Fin m := (f.symm b₂).1
  let K' : Set (Fin m) := Subtype.val '' (f.symm '' K)
  change (CIStatement.mkStmt b₁ b₂ K ∈ ciStatements Set.univ ∧
      ((unifCapCI m).contract {e}).Indep a₁ a₂ K') ↔ _
  have he_not : e ∉ K' := fun ⟨x, _, hEq⟩ ↦ x.2.2 (mem_singleton_iff.mpr hEq)
  have hset : K' ∪ ({e} ∩ Set.univ) = insert e K' := by ext x; simp
  have hcard : (insert e K').ncard = K.ncard + 1 := by
    rw [ncard_insert_of_notMem he_not K'.toFinite]
    dsimp [K']; rw [ncard_image_of_injective _ Subtype.val_injective,
      ncard_image_of_injective _ f.symm.injective]
  rw [contract_unifCapCI_of_nonempty hm (singleton_nonempty e), matroidCI_contract,
    CIStructure.contract_indep_iff, matroidCI_ground, unif_ground,
    matroidCI_unif_indep_iff (by omega : 1 ≤ m - 1),
    matroidCI_unif_indep_iff (by omega : 1 ≤ m - 2), hset, hcard]
  refine ⟨fun ⟨hs, _, _, hne⟩ ↦ ⟨hs, by omega⟩, fun ⟨hs, hne⟩ ↦ ⟨hs, ?_⟩⟩
  have hdel := pullback_mem_ciStatements_sdiff e f hs
  obtain ⟨hne', hb₁, hb₂, -, hb₁K, hb₂K⟩ := mem_ciStatements_mkStmt_iff.mp hdel
  exact ⟨hdel, mem_ciStatements_mkStmt_iff.mpr ⟨hne', mem_univ _, mem_univ _, subset_univ _,
    fun h ↦ (mem_insert_iff.mp h).elim hb₁.2 hb₁K,
    fun h ↦ (mem_insert_iff.mp h).elim hb₂.2 hb₂K⟩, by omega⟩

/-- Single-element contraction from `unifCapCI m` (`3 ≤ m`) produces a matroid CI-structure. -/
theorem isMatroidCI_contract_unifCapCI {m : ℕ} (hm : 3 ≤ m) (e : Fin m) :
    ((unifCapCI m).contract {e}).IsMatroidCI := by
  rw [contract_unifCapCI_of_nonempty hm (singleton_nonempty e)]; exact matroidCI_isMatroidCI _

/-- Every minor of `unifCapCI m` (`3 ≤ m`) is `unifCapCI m` itself or a matroid CI-structure. -/
theorem eq_or_isMatroidCI_of_isMinor_unifCapCI {m : ℕ} (hm : 3 ≤ m) {𝒢' : CIStructure (Fin m)}
    (hmin : 𝒢'.IsMinor (unifCapCI m)) : 𝒢' = unifCapCI m ∨ 𝒢'.IsMatroidCI := by
  have haux : ∀ {𝒢₁ 𝒢₂ : CIStructure (Fin m)}, 𝒢₁.IsMinor 𝒢₂ → 𝒢₂ = unifCapCI m →
      𝒢₁ = unifCapCI m ∨ 𝒢₁.IsMatroidCI := fun {𝒢₁ 𝒢₂} h ↦ by
    induction h with
    | refl => exact Or.inl
    | delete _ A ih =>
      intro hEq; rcases ih hEq with rfl | hCI
      · rcases A.eq_empty_or_nonempty with rfl | hAne
        · refine Or.inl (CIStructure.ext_indep (by simp) fun i j K ↦ ?_)
          simp only [CIStructure.delete_indep_iff, sdiff_empty]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.mem_ciStatements⟩⟩
        · exact Or.inr (delete_unifCapCI_of_nonempty hm hAne ▸ matroidCI_isMatroidCI _)
      · exact Or.inr (hCI.delete A)
    | contract _ A ih =>
      intro hEq; rcases ih hEq with rfl | hCI
      · rcases A.eq_empty_or_nonempty with rfl | hAne
        · exact Or.inl (CIStructure.ext_indep (by simp) fun i j K ↦ by
            simp only [CIStructure.contract_indep_iff, sdiff_empty, empty_inter, union_empty]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.mem_ciStatements, h⟩⟩)
        · exact Or.inr (contract_unifCapCI_of_nonempty hm hAne ▸ matroidCI_isMatroidCI _)
      · exact Or.inr (hCI.contract A)
  exact haux hmin rfl

/-- Every proper minor of `unifCapCI m` (`3 ≤ m`) is a matroid CI-structure. -/
theorem isMatroidCI_proper_minor_unifCapCI {m : ℕ} (hm : 3 ≤ m) {𝒢' : CIStructure (Fin m)}
    (hmin : 𝒢'.IsMinor (unifCapCI m)) (hne : 𝒢' ≠ unifCapCI m) : 𝒢'.IsMatroidCI :=
  (eq_or_isMatroidCI_of_isMinor_unifCapCI hm hmin).resolve_left hne

/-- **Section 2 Theorem**: No finite set `ℱ` of forbidden CI-structure minors characterizes
matroid CI-structures on finite ground sets `[n]`. -/
theorem not_finite_forbidden_minors_matroidCI :
    ¬ ∃ ℱ : Finset (Σ k : ℕ, CIStructure (Fin k)),
      ∀ (n : ℕ) (𝒢 : CIStructure (Fin n)), 𝒢.ground = Set.univ →
        (𝒢.IsMatroidCI ↔ ∀ p ∈ ℱ, ¬ 𝒢.HasIsoMinor p.2) := by
  classical
  rintro ⟨ℱ, hℱ⟩
  let m : ℕ := max 3 (ℱ.sup Sigma.fst + 1)
  have hm3 : 3 ≤ m := le_max_left _ _
  have hnot : ¬ ∀ p ∈ ℱ, ¬ (unifCapCI m).HasIsoMinor p.2 :=
    fun hall ↦ not_isMatroidCI_unifCapCI hm3 ((hℱ m (unifCapCI m) rfl).mpr hall)
  push Not at hnot; obtain ⟨p, hpℱ, 𝒢', hmin, hiso⟩ := hnot
  have hp_lt : p.1 < m :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := Sigma.fst) hpℱ)) (le_max_right _ _)
  have hp_ncard : p.2.ground.ncard ≤ p.1 := by
    simpa using ncard_le_ncard (subset_univ p.2.ground) finite_univ
  have h𝒢'_lt : 𝒢'.ground.ncard < (unifCapCI m).ground.ncard := by
    rw [hiso.ncard_ground_eq, unifCapCI_ground, show (Set.univ : Set (Fin m)).ncard = m by simp]
    omega
  have hCI' := isMatroidCI_proper_minor_unifCapCI hm3 hmin (fun hEq ↦ (hEq ▸ h𝒢'_lt).false)
  let f := Fintype.equivFin 𝒢'.ground
  let ℳ := 𝒢'.reindexGround f
  have hiso_ℳ : 𝒢'.IsIso ℳ := 𝒢'.isIso_reindexGround f
  exact (hℱ _ ℳ rfl).mp (hiso_ℳ.isMatroidCI_iff.mp hCI') p hpℱ ⟨ℳ, .refl ℳ, hiso_ℳ.symm.trans hiso⟩

end UnifCapFamily

section ErrataWitnesses

/-- The verbatim CI-structure `𝒢_4 := 𝒜_4 \ {(01|∅), (ij|K) : ijK = univ}` on `Fin 4`. -/
def verbatimGm4 : CIStructure (Fin 4) where
  ground := Set.univ
  carrier := {s ∈ ciStatements (Set.univ : Set (Fin 4)) |
    s ≠ CIStatement.mkStmt 0 1 ∅ ∧
      ∀ i j : Fin 4, s.pair = s(i, j) → insert i (insert j s.cond) ≠ Set.univ}
  subset_ciStatements _ hs := hs.1

/-- **Erratum witness 1**: `verbatimGm4` fails `(SG)` on `0 ⊥⊥ 2 | ∅` and `0 ⊥⊥ 1 | {2}`, and its
deletion `verbatimGm4.delete {3}` is not a matroid CI-structure. -/
theorem erratum_verbatim_Gm_not_semiGraphoid :
    ¬ verbatimGm4.IsSemiGraphoid ∧ ¬ (verbatimGm4.delete {3}).IsMatroidCI := by
  have h02 : verbatimGm4.Indep 0 2 ∅ :=
    ⟨mem_ciStatements_mkStmt_iff.mpr ⟨by decide, mem_univ _, mem_univ _, empty_subset _,
      notMem_empty _, notMem_empty _⟩, fun hEq ↦ by
        rcases Sym2.eq_iff.mp (congr_arg CIStatement.pair hEq) with ⟨_, h⟩ | ⟨h, _⟩ <;>
          revert h <;> decide, fun a b hp hEq ↦ by
        have h3 : (3 : Fin 4) ∈ insert a (insert b (∅ : Set (Fin 4))) := hEq ▸ mem_univ 3
        rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at h3⟩
  have h01_2 : verbatimGm4.Indep 0 1 {2} :=
    ⟨mem_ciStatements_mkStmt_iff.mpr ⟨by decide, mem_univ _, mem_univ _, subset_univ _,
      by decide, by decide⟩, fun hEq ↦ notMem_empty (2 : Fin 4)
        ((by simpa using congr_arg CIStatement.cond hEq : ({2} : Set (Fin 4)) = ∅) ▸
          mem_singleton 2), fun a b hp hEq ↦ by
        have h3 : (3 : Fin 4) ∈ insert a (insert b ({2} : Set (Fin 4))) := hEq ▸ mem_univ 3
        rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at h3⟩
  have hnot01 : ¬ verbatimGm4.Indep 0 1 ∅ := fun h ↦ h.2.1 rfl
  refine ⟨fun hSG ↦ hnot01 (hSG (by decide) (by decide) (by decide) (mem_univ _) (mem_univ _)
      (mem_univ _) (empty_subset _) (notMem_empty _) (notMem_empty _) (notMem_empty _) h02
      (by simpa using h01_2)).1, fun hCI ↦ ?_⟩
  have h02' : (verbatimGm4.delete {3}).Indep 0 2 ∅ :=
    ⟨h02, mem_ciStatements_mkStmt_iff.mpr ⟨by decide, by simp [verbatimGm4], by simp [verbatimGm4],
      empty_subset _, notMem_empty _, notMem_empty _⟩⟩
  have h01_2' : (verbatimGm4.delete {3}).Indep 0 1 (insert 2 ∅) := by
    rw [insert_empty_eq]
    exact ⟨h01_2, mem_ciStatements_mkStmt_iff.mpr ⟨by decide, by simp [verbatimGm4],
      by simp [verbatimGm4], singleton_subset_iff.mpr (by simp [verbatimGm4]),
      by decide, by decide⟩⟩
  exact hnot01 (hCI.1 (by decide) (by decide) (by decide) (by simp [verbatimGm4])
    (by simp [verbatimGm4]) (by simp [verbatimGm4]) (empty_subset _) (notMem_empty _)
    (notMem_empty _) (notMem_empty _) h02' h01_2').1.1

/-- Disjointness of `{0, 1}` and `{2, 3}` in `Fin 4`. -/
lemma disjoint_fin4_halves : Disjoint ({0, 1} : Set (Fin 4)) ({2, 3} : Set (Fin 4)) :=
  disjoint_left.mpr fun x hx hy ↦ by
    rcases hx with rfl | rfl <;> rcases hy with h | h <;> revert h <;> decide

/-- The sum-of-ranks function `h(X) = r_{U_{1,2} ⊕ U_{2,2}}(X) + r_{U_{3,4}}(X)` on `Fin 4`. -/
noncomputable def sumOfRanksFun4 (X : Set (Fin 4)) : ℕ :=
  ((Matroid.unifOn ({0, 1} : Set (Fin 4)) 1).disjointSum
    (Matroid.unifOn ({2, 3} : Set (Fin 4)) 2) disjoint_fin4_halves).rk X + (Matroid.unif 3 4).rk X

/-- The semimatroid `𝒢̃_4` on `Fin 4` defined by `sumOfRanksFun4`. -/
noncomputable def sumOfRanksGm4 : CIStructure (Fin 4) where
  ground := Set.univ
  carrier := {s ∈ ciStatements (Set.univ : Set (Fin 4)) |
    ∀ i j : Fin 4, s.pair = s(i, j) →
      sumOfRanksFun4 (insert i s.cond) + sumOfRanksFun4 (insert j s.cond) =
        sumOfRanksFun4 (insert i (insert j s.cond)) + sumOfRanksFun4 s.cond}
  subset_ciStatements _ hs := hs.1

private lemma ncard_fin4_eq_card_filter (S : Set (Fin 4)) [DecidablePred (· ∈ S)] :
    S.ncard = (Finset.univ.filter (· ∈ S)).card := by
  rw [Set.ncard_eq_toFinset_card _ S.toFinite]; congr 1; ext x; simp

/-- **Erratum witness 2**: contracting `2 : Fin 4` from `sumOfRanksGm4` violates `(MCI)` and is not
a matroid CI-structure. -/
theorem erratum_sumOfRanks_Gm_contract_not_matroidCI :
    ¬ (sumOfRanksGm4.contract {2}).IsMatroidCI := by
  intro hCI
  have hrk : ∀ X : Set (Fin 4), [DecidablePred (· ∈ X)] → sumOfRanksFun4 X =
      min (Finset.univ.filter (fun x : Fin 4 ↦ x ∈ X ∧ (x = 0 ∨ x = 1))).card 1 +
      min (Finset.univ.filter (fun x : Fin 4 ↦ x ∈ X ∧ (x = 2 ∨ x = 3))).card 2 +
      min (Finset.univ.filter (· ∈ X)).card 3 := fun X _ ↦ by
    dsimp [sumOfRanksFun4]
    rw [(Matroid.unifOn ({0, 1} : Set (Fin 4)) 1).disjointSum_rk
      (N := Matroid.unifOn ({2, 3} : Set (Fin 4)) 2) disjoint_fin4_halves
      ((Matroid.unifOn _ 1).isRkFinite_of_finite X.toFinite)
      ((Matroid.unifOn _ 2).isRkFinite_of_finite X.toFinite),
      unifOn_rk_eq (toFinite _) 1 X, unifOn_rk_eq (toFinite _) 2 X, unif_rk_eq 3 4 X,
      ncard_fin4_eq_card_filter (X ∩ {0, 1}), ncard_fin4_eq_card_filter (X ∩ {2, 3}),
      ncard_fin4_eq_card_filter X]; rfl
  have hnot_01_2 : ¬ sumOfRanksGm4.Indep 0 1 {2} := fun ⟨_, h⟩ ↦
    absurd (by simpa only [CIStatement.mkStmt_cond, hrk] using h 0 1 rfl) (by decide)
  have hnot_03_12 : ¬ sumOfRanksGm4.Indep 0 3 {1, 2} := fun ⟨_, h⟩ ↦
    absurd (by simpa only [CIStatement.mkStmt_cond, hrk] using h 0 3 rfl) (by decide)
  have hset0 : (∅ : Set (Fin 4)) ∪ ({2} ∩ sumOfRanksGm4.ground) = {2} := by
    ext x; simp [sumOfRanksGm4]
  have hdep : (sumOfRanksGm4.contract {2}).Dep 0 1 ∅ :=
    ⟨mem_ciStatements_mkStmt_iff.mpr ⟨by decide, by simp [sumOfRanksGm4], by simp [sumOfRanksGm4],
      empty_subset _, notMem_empty _, notMem_empty _⟩,
      fun h ↦ hnot_01_2 (hset0 ▸ ((CIStructure.contract_indep_iff _ _ _ _ _).mp h).2)⟩
  have hind := hCI.2 (i := 0) (j := 1) (l := 3) (K := ∅) (L := ∅) (by decide) (by decide)
    (by decide) (by simp [sumOfRanksGm4]) (by simp [sumOfRanksGm4]) (by simp [sumOfRanksGm4])
    (empty_subset _) (empty_subset _) disjoint_bot_left (notMem_empty _) (notMem_empty _)
    (notMem_empty _) (notMem_empty _) (notMem_empty _) (notMem_empty _) hdep
  have hset : insert (1 : Fin 4) ((∅ : Set (Fin 4)) ∪ ∅) ∪ ({2} ∩ sumOfRanksGm4.ground) = {1, 2} :=
    by ext x; simp [sumOfRanksGm4, or_comm]
  exact hnot_03_12 (hset ▸ ((CIStructure.contract_indep_iff _ _ _ _ _).mp hind).2)
end ErrataWitnesses
end Papers.arxiv_2303_06668
