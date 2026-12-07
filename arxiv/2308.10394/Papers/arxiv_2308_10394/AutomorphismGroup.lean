module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Schröder, "Small Representations of
   Permutation Groups by Embedding the Domain in an Ordered Set", arXiv:2308.10394,
   https://arxiv.org/abs/2308.10394v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10394.Fence
public import Papers.arxiv_2308_10394.BlockPartition
public import Papers.arxiv_2308_10394.PosetConstruction

/-!
# Automorphism Group of `RepElem G p` (Theorem `repwithblocks`)

This module proves that for any subgroup `G ≤ Equiv.Perm (Fin n)` and partition
`p : Setoid.Partitions (Fin n)` (and in particular any `BlockPartition G` or
`InvariantBlockSystem G`), the order automorphism group `RepElem G p ≃o RepElem G p` is
isomorphic as a group to `G` via restriction `Ψ ↦ Ψ|_T` to the domain layer `domSet G p`.
All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2308_10394

section Forward

variable {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))} {p : Setoid.Partitions (Fin n)}

/-- Left composition of a restricted permutation `μ ∈ G|_B` with `σ ∈ G`. -/
def phiRestrict {B : Set (Fin n)} (σ : G) (μ : ↥(restrictedSet G B)) :
    ↥(restrictedSet G B) :=
  ⟨fun x ↦ σ.1 (μ.1 x), by
    obtain ⟨θ, hθ, h⟩ := mem_restrictedSet_iff.mp μ.2
    exact mem_restrictedSet_iff.mpr ⟨σ.1 * θ, G.mul_mem σ.2 hθ, fun x ↦ by
      simp [Equiv.Perm.mul_apply, h x]⟩⟩

@[simp] theorem phiRestrict_apply {B : Set (Fin n)} (σ : G) (μ : ↥(restrictedSet G B))
    (x : B) : (phiRestrict σ μ).1 x = σ.1 (μ.1 x) := by rfl

@[simp] theorem phiRestrict_one {B : Set (Fin n)} (μ : ↥(restrictedSet G B)) :
    phiRestrict (1 : G) μ = μ :=
  Subtype.ext (funext fun _ ↦ rfl)

theorem phiRestrict_mul {B : Set (Fin n)} (σ₁ σ₂ : G) (μ : ↥(restrictedSet G B)) :
    phiRestrict (σ₁ * σ₂) μ = phiRestrict σ₁ (phiRestrict σ₂ μ) :=
  Subtype.ext (funext fun _ ↦ rfl)

theorem phiRestrict_restrictToBlock {B : Set (Fin n)} (σ θ : G)
    (hθ : restrictToBlock B θ.1 ∈ restrictedSet G B)
    (hστ : restrictToBlock B (σ * θ).1 ∈ restrictedSet G B) :
    phiRestrict σ ⟨restrictToBlock B θ.1, hθ⟩ = ⟨restrictToBlock B (σ * θ).1, hστ⟩ := by
  ext x; simp [phiRestrict_apply, restrictToBlock_apply, Equiv.Perm.mul_apply]

/-- The poset automorphism underlying `Φ_σ` on `RepElem G p`. -/
def phiFun (σ : G) : RepElem G p → RepElem G p
  | .fence x => .fence x
  | .group θ => .group (σ * θ)
  | .restrict B μ j => .restrict B (phiRestrict σ μ) j
  | .dom t => .dom (σ.1 t)

@[simp] theorem phiFun_fence (σ : G) (x : Fence n) :
    phiFun (p := p) σ (.fence x) = .fence x := by simp [phiFun]

@[simp] theorem phiFun_group (σ θ : G) :
    phiFun (p := p) σ (.group θ) = .group (σ * θ) := by simp [phiFun]

@[simp] theorem phiFun_restrict (σ : G) (B : ↥p.1) (μ : ↥(restrictedSet G B.1))
    (j : ↥B.1) :
    phiFun (p := p) σ (.restrict B μ j) = .restrict B (phiRestrict σ μ) j := by simp [phiFun]

@[simp] theorem phiFun_dom (σ : G) (t : Fin n) :
    phiFun (p := p) σ (.dom t) = .dom (σ.1 t) := by simp [phiFun]

@[simp] theorem phiFun_one (x : RepElem G p) : phiFun (1 : G) x = x := by
  rcases x with a | θ | ⟨B, μ, j⟩ | t <;> simp

theorem phiFun_mul (σ₁ σ₂ : G) (x : RepElem G p) :
    phiFun (σ₁ * σ₂) x = phiFun σ₁ (phiFun σ₂ x) := by
  rcases x with a | θ | ⟨B, μ, j⟩ | t <;> simp [mul_assoc, phiRestrict_mul, Equiv.Perm.mul_apply]

theorem phiFun_genRel {σ : G} {x y : RepElem G p} (h : RepElem.GenRel x y) :
    RepElem.GenRel (phiFun σ x) (phiFun σ y) := by
  cases h with
  | fence h => exact .fence h
  | upper_restrict h => exact .upper_restrict h
  | restrict_dom h => exact .restrict_dom (by simp [phiRestrict_apply, h])
  | group_restrict h =>
      refine .group_restrict (funext fun x ↦ ?_)
      simp [phiRestrict_apply, restrictToBlock_apply, h, Equiv.Perm.mul_apply]

theorem phiFun_mono (σ : G) : Monotone (phiFun (p := p) σ) := by
  intro x y hxy
  rw [repElem_le_iff_reflTransGen] at hxy ⊢
  induction hxy with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (phiFun_genRel hbc)

/-- Order automorphism `Φ_σ : RepElem G p ≃o RepElem G p` associated to `σ : G`. -/
def phiOrderIso (σ : G) : RepElem G p ≃o RepElem G p where
  toFun := phiFun σ
  invFun := phiFun σ⁻¹
  left_inv x := by rw [← phiFun_mul, inv_mul_cancel, phiFun_one]
  right_inv x := by rw [← phiFun_mul, mul_inv_cancel, phiFun_one]
  map_rel_iff' {x y} := by
    refine ⟨fun h ↦ ?_, fun h ↦ phiFun_mono σ h⟩
    have h' := phiFun_mono (p := p) σ⁻¹ h
    change phiFun σ⁻¹ (phiFun σ x) ≤ phiFun σ⁻¹ (phiFun σ y) at h'
    rwa [← phiFun_mul, ← phiFun_mul, inv_mul_cancel, phiFun_one, phiFun_one] at h'

@[simp] theorem phiOrderIso_apply (σ : G) (x : RepElem G p) :
    phiOrderIso (p := p) σ x = phiFun σ x := by rfl

@[simp] theorem phiOrderIso_symm_apply (σ : G) (x : RepElem G p) :
    (phiOrderIso (p := p) σ).symm x = phiFun σ⁻¹ x := by rfl

/-- Group homomorphism `σ ↦ Φ_σ` from `G` into `RepElem G p ≃o RepElem G p`. -/
def phiHom (G : Subgroup (Equiv.Perm (Fin n))) (p : Setoid.Partitions (Fin n)) :
    G →* (RepElem G p ≃o RepElem G p) where
  toFun := phiOrderIso
  map_one' := by ext x; simp
  map_mul' σ₁ σ₂ := by ext x; exact phiFun_mul σ₁ σ₂ x

@[simp] theorem phiHom_apply (σ : G) (x : RepElem G p) :
    phiHom G p σ x = phiFun σ x := by rfl

theorem phiHom_fence (σ : G) (x : Fence n) :
    phiHom G p σ (.fence x) = .fence x := by simp

theorem phiHom_group (σ θ : G) :
    phiHom G p σ (.group θ) = .group (σ * θ) := by simp

theorem phiHom_restrict (σ : G) (B : ↥p.1) (μ : ↥(restrictedSet G B.1)) (j : ↥B.1) :
    phiHom G p σ (.restrict B μ j) = .restrict B (phiRestrict σ μ) j := by simp

theorem phiHom_dom (σ : G) (t : Fin n) :
    phiHom G p σ (.dom t) = .dom (σ.1 t) := by simp

end Forward

section Restriction

variable {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))} {p : Setoid.Partitions (Fin n)}

/-- An order automorphism `Ψ` maps `domSet G p` into itself. -/
theorem exists_dom_of_apply_dom (Ψ : RepElem G p ≃o RepElem G p) (t : Fin n) :
    ∃ t' : Fin n, Ψ (.dom t) = .dom t' :=
  (isMax_repElem_iff t.pos (Ψ (.dom t))).mp
    (Ψ.isMax_apply.mpr ((isMax_repElem_iff t.pos (.dom t)).mpr ⟨t, rfl⟩))

private noncomputable def restrictPermFun (Ψ : RepElem G p ≃o RepElem G p) (t : Fin n) : Fin n :=
  (exists_dom_of_apply_dom Ψ t).choose

private theorem restrictPermFun_spec (Ψ : RepElem G p ≃o RepElem G p) (t : Fin n) :
    Ψ (.dom t) = .dom (restrictPermFun Ψ t) :=
  (exists_dom_of_apply_dom Ψ t).choose_spec

/-- Group homomorphism `Ψ ↦ Ψ|_T` restricting an order automorphism of `RepElem G p` to
`Equiv.Perm (Fin n)`. -/
noncomputable def restrictToPermHom (G : Subgroup (Equiv.Perm (Fin n)))
    (p : Setoid.Partitions (Fin n)) :
    (RepElem G p ≃o RepElem G p) →* Equiv.Perm (Fin n) where
  toFun Ψ :=
    { toFun := restrictPermFun Ψ
      invFun := restrictPermFun Ψ.symm
      left_inv := fun t ↦ RepElem.dom.inj (by
        rw [← restrictPermFun_spec Ψ.symm, ← restrictPermFun_spec Ψ, Ψ.symm_apply_apply])
      right_inv := fun t ↦ RepElem.dom.inj (by
        rw [← restrictPermFun_spec Ψ, ← restrictPermFun_spec Ψ.symm, Ψ.apply_symm_apply]) }
  map_one' := Equiv.ext fun t ↦ RepElem.dom.inj (by
    change RepElem.dom (restrictPermFun (1 : RepElem G p ≃o RepElem G p) t) = RepElem.dom t
    rw [← restrictPermFun_spec]; rfl)
  map_mul' Ψ₁ Ψ₂ := Equiv.ext fun t ↦ RepElem.dom.inj (by
    change RepElem.dom (restrictPermFun (Ψ₁ * Ψ₂) t) =
      RepElem.dom (restrictPermFun Ψ₁ (restrictPermFun Ψ₂ t))
    rw [← restrictPermFun_spec Ψ₁, ← restrictPermFun_spec Ψ₂, ← restrictPermFun_spec (Ψ₁ * Ψ₂)]
    rfl)

theorem restrictToPermHom_apply_dom (Ψ : RepElem G p ≃o RepElem G p) (t : Fin n) :
    Ψ (.dom t) = .dom (restrictToPermHom G p Ψ t) :=
  restrictPermFun_spec Ψ t

@[simp] theorem restrictToPermHom_phiHom (σ : G) :
    restrictToPermHom G p (phiHom G p σ) = σ.1 :=
  Equiv.ext fun t ↦
    RepElem.dom.inj ((restrictToPermHom_apply_dom (phiHom G p σ) t).symm.trans (phiHom_dom σ t))

end Restriction

section Uniqueness

variable {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))} {p : Setoid.Partitions (Fin n)}

/-- `Ψ` maps `lowerFenceSet G p` into `lowerFenceSet G p`. -/
theorem exists_lower_of_apply_lower (Ψ : RepElem G p ≃o RepElem G p) (i : Fin n) :
    ∃ i' : Fin n, Ψ (.fence (.lower i)) = .fence (.lower i') := by
  have hmin : IsMin (Ψ (.fence (.lower i))) :=
    Ψ.isMin_apply.mpr ((isMin_repElem_iff (.fence (.lower i))).mpr (Or.inl ⟨i, rfl⟩))
  rcases (isMin_repElem_iff (Ψ (.fence (.lower i)))).mp hmin with
      ⟨i', hi'⟩ | ⟨θ', hθ'⟩
  · exact ⟨i', hi'⟩
  · exfalso
    obtain ⟨b, c, d, h1, h2, h3⟩ := exists_four_chain_of_fence_lower (G := G) (p := p) i
    refine not_exists_four_chain_of_group θ' ⟨Ψ b, Ψ c, Ψ d, ?_, ?_, ?_⟩
    · rw [← hθ', Ψ.lt_iff_lt]; exact h1
    · exact Ψ.lt_iff_lt.mpr h2
    · exact Ψ.lt_iff_lt.mpr h3

/-- `Ψ` maps `groupSet G p` into `groupSet G p`. -/
theorem exists_group_of_apply_group (Ψ : RepElem G p ≃o RepElem G p) (θ : G) :
    ∃ θ' : G, Ψ (.group θ) = .group θ' := by
  have hmin : IsMin (Ψ (.group θ)) :=
    Ψ.isMin_apply.mpr ((isMin_repElem_iff (.group θ)).mpr (Or.inr ⟨θ, rfl⟩))
  rcases (isMin_repElem_iff (Ψ (.group θ))).mp hmin with ⟨i', hi'⟩ | ⟨θ', hθ'⟩
  · exfalso
    obtain ⟨b, c, d, h1, h2, h3⟩ := exists_four_chain_of_fence_lower (G := G) (p := p) i'
    refine not_exists_four_chain_of_group θ ⟨Ψ.symm b, Ψ.symm c, Ψ.symm d, ?_, ?_, ?_⟩
    · rw [← Ψ.lt_iff_lt, Ψ.apply_symm_apply, hi']; exact h1
    · rw [← Ψ.lt_iff_lt, Ψ.apply_symm_apply, Ψ.apply_symm_apply]; exact h2
    · rw [← Ψ.lt_iff_lt, Ψ.apply_symm_apply, Ψ.apply_symm_apply]; exact h3
  · exact ⟨θ', hθ'⟩

/-- `Ψ` maps `upperFenceSet G p` into `upperFenceSet G p`. -/
theorem exists_upper_of_apply_upper (Ψ : RepElem G p ≃o RepElem G p) (i : Fin n) :
    ∃ i' : Fin n, Ψ (.fence (.upper i)) = .fence (.upper i') := by
  have hn : 0 < n := i.pos
  have hnmin : ¬ IsMin (Ψ (.fence (.upper i))) := by
    rw [Ψ.isMin_apply, isMin_repElem_iff]
    rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩)
  have hnmax : ¬ IsMax (Ψ (.fence (.upper i))) := by
    rw [Ψ.isMax_apply, isMax_repElem_iff hn]
    rintro ⟨_, ⟨⟩⟩
  rcases h : Ψ (.fence (.upper i)) with (j | k) | θ | ⟨B, μ, j⟩ | t
  · exfalso; exact hnmin ((isMin_repElem_iff _).mpr (Or.inl ⟨j, h⟩))
  · exact ⟨k, rfl⟩
  · exfalso; exact hnmin ((isMin_repElem_iff _).mpr (Or.inr ⟨θ, h⟩))
  · exfalso
    obtain ⟨a, b, h1, h2⟩ := exists_three_chain_to_restrict (G := G) (p := p) B μ j
    refine not_exists_three_chain_to_fence_upper (G := G) (p := p) i ⟨Ψ.symm a, Ψ.symm b, ?_, ?_⟩
    · rw [← Ψ.lt_iff_lt, Ψ.apply_symm_apply, Ψ.apply_symm_apply]; exact h1
    · rw [← Ψ.lt_iff_lt, Ψ.apply_symm_apply, h]; exact h2
  · exfalso; exact hnmax ((isMax_repElem_iff hn _).mpr ⟨t, h⟩)

/-- `Ψ` maps `restrictSet G p` into `restrictSet G p`. -/
theorem exists_restrict_of_apply_restrict (Ψ : RepElem G p ≃o RepElem G p)
    (B : ↥p.1) (μ : ↥(restrictedSet G B.1)) (j : ↥B.1) :
    ∃ (B' : ↥p.1) (μ' : ↥(restrictedSet G B'.1)) (j' : ↥B'.1),
      Ψ (.restrict B μ j) = .restrict B' μ' j' := by
  have hn : 0 < n := j.1.pos
  have hnmin : ¬ IsMin (Ψ (.restrict B μ j)) := by
    rw [Ψ.isMin_apply, isMin_repElem_iff]
    rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩)
  have hnmax : ¬ IsMax (Ψ (.restrict B μ j)) := by
    rw [Ψ.isMax_apply, isMax_repElem_iff hn]
    rintro ⟨_, ⟨⟩⟩
  rcases h : Ψ (.restrict B μ j) with (i | k) | θ | ⟨B', μ', j'⟩ | t
  · exfalso; exact hnmin ((isMin_repElem_iff _).mpr (Or.inl ⟨i, h⟩))
  · exfalso
    obtain ⟨a, b, h1, h2⟩ := exists_three_chain_to_restrict B μ j
    refine not_exists_three_chain_to_fence_upper (G := G) (p := p) k ⟨Ψ a, Ψ b, ?_, ?_⟩
    · exact Ψ.lt_iff_lt.mpr h1
    · rw [← h]; exact Ψ.lt_iff_lt.mpr h2
  · exfalso; exact hnmin ((isMin_repElem_iff _).mpr (Or.inr ⟨θ, h⟩))
  · exact ⟨B', μ', j', rfl⟩
  · exfalso; exact hnmax ((isMax_repElem_iff hn _).mpr ⟨t, h⟩)

/-- `Ψ` maps `fenceSet G p` into `fenceSet G p`. -/
theorem exists_fence_of_apply_fence (Ψ : RepElem G p ≃o RepElem G p) (a : Fence n) :
    ∃ b : Fence n, Ψ (.fence a) = .fence b := by
  cases a with
  | lower i => obtain ⟨i', hi'⟩ := exists_lower_of_apply_lower Ψ i; exact ⟨.lower i', hi'⟩
  | upper i => obtain ⟨i', hi'⟩ := exists_upper_of_apply_upper Ψ i; exact ⟨.upper i', hi'⟩

/-- Restriction of `Ψ` to an order automorphism of `Fence n`. -/
noncomputable def fenceRestrictOrderIso (Ψ : RepElem G p ≃o RepElem G p) :
    Fence n ≃o Fence n where
  toFun a := (exists_fence_of_apply_fence Ψ a).choose
  invFun b := (exists_fence_of_apply_fence Ψ.symm b).choose
  left_inv a := RepElem.fence.inj (by
    rw [← (exists_fence_of_apply_fence Ψ.symm _).choose_spec,
      ← (exists_fence_of_apply_fence Ψ a).choose_spec, Ψ.symm_apply_apply])
  right_inv b := RepElem.fence.inj (by
    rw [← (exists_fence_of_apply_fence Ψ _).choose_spec,
      ← (exists_fence_of_apply_fence Ψ.symm b).choose_spec, Ψ.apply_symm_apply])
  map_rel_iff' {a b} := by
    change (exists_fence_of_apply_fence Ψ a).choose ≤
      (exists_fence_of_apply_fence Ψ b).choose ↔ a ≤ b
    rw [← repElem_fence_le_fence_iff (G := G) (p := p),
      ← (exists_fence_of_apply_fence Ψ a).choose_spec,
      ← (exists_fence_of_apply_fence Ψ b).choose_spec,
      Ψ.le_iff_le, repElem_fence_le_fence_iff]

/-- Every automorphism of `RepElem G p` fixes the fence pointwise. -/
@[simp] theorem apply_fence_eq (Ψ : RepElem G p ≃o RepElem G p) (a : Fence n) :
    Ψ (.fence a) = .fence a := by
  have h1 := (exists_fence_of_apply_fence Ψ a).choose_spec
  have h2 : (exists_fence_of_apply_fence Ψ a).choose = a :=
    fence_orderIso_apply (fenceRestrictOrderIso Ψ) a
  exact h1.trans (congrArg RepElem.fence h2)

/-- `Ψ` preserves the block `B` and index `j` of every element in `restrictSet G p`. -/
theorem exists_restrict_same_block_of_apply (Ψ : RepElem G p ≃o RepElem G p)
    (B : ↥p.1) (μ : ↥(restrictedSet G B.1)) (j : ↥B.1) :
    ∃ ν : ↥(restrictedSet G B.1), Ψ (.restrict B μ j) = .restrict B ν j := by
  obtain ⟨B', μ', j', h⟩ := exists_restrict_of_apply_restrict Ψ B μ j
  have hlt : (RepElem.fence (.upper j.1) : RepElem G p) < .restrict B' μ' j' := by
    rw [← apply_fence_eq Ψ (.upper j.1), ← h, Ψ.lt_iff_lt]
    simp
  have hj : j.1 = j'.1 := (repElem_fence_upper_lt_restrict_iff j.1 B' μ' j').mp hlt
  have hBeq : B' = B := Subtype.ext
    (Setoid.eq_of_mem_eqv_class p.2.2 B'.2 j'.2 B.2 (hj ▸ j.2))
  subst hBeq
  have hj' : j' = j := Subtype.ext hj.symm
  subst hj'
  exact ⟨μ', h⟩

private theorem apply_group_eval_at (Ψ : RepElem G p ≃o RepElem G p) (θ θ' : G)
    (hθ' : Ψ (.group θ) = .group θ') (k : Fin n) :
    θ'.1 k = restrictToPermHom G p Ψ (θ.1 k) := by
  obtain ⟨B, ⟨hB, hkB⟩, _⟩ := p.2.2 k
  let μ : ↥(restrictedSet G B) := ⟨restrictToBlock B θ.1,
    mem_restrictedSet_iff.mpr ⟨θ.1, θ.2, fun x ↦ restrictToBlock_apply B θ.1 x⟩⟩
  obtain ⟨ν, hν⟩ := exists_restrict_same_block_of_apply Ψ ⟨B, hB⟩ μ ⟨k, hkB⟩
  have h1 : (RepElem.group θ' : RepElem G p) < .restrict ⟨B, hB⟩ ν ⟨k, hkB⟩ := by
    rw [← hθ', ← hν, Ψ.lt_iff_lt]
    simp [μ]
  have hνeq : ν.1 = restrictToBlock B θ'.1 := (repElem_group_lt_restrict_iff _ _ _ _).mp h1
  have h2 : (RepElem.restrict ⟨B, hB⟩ ν ⟨k, hkB⟩ : RepElem G p) <
      .dom (restrictToPermHom G p Ψ (μ.1 ⟨k, hkB⟩)) := by
    rw [← hν, ← restrictToPermHom_apply_dom Ψ (μ.1 ⟨k, hkB⟩), Ψ.lt_iff_lt]
    simp
  have hval : ν.1 ⟨k, hkB⟩ = restrictToPermHom G p Ψ (μ.1 ⟨k, hkB⟩) :=
    (repElem_restrict_lt_dom_iff _ _ _ _).mp h2
  have hL : ν.1 ⟨k, hkB⟩ = θ'.1 k := by rw [hνeq, restrictToBlock_apply]
  have hR : μ.1 ⟨k, hkB⟩ = θ.1 k := restrictToBlock_apply B θ.1 ⟨k, hkB⟩
  rw [← hL, hval, hR]

/-- For every automorphism `Ψ` of `RepElem G p`, `restrictToPermHom G p Ψ` belongs to `G`. -/
theorem mem_G_of_restrictToPermHom (Ψ : RepElem G p ≃o RepElem G p) :
    restrictToPermHom G p Ψ ∈ G := by
  obtain ⟨θ₁, hθ₁⟩ := exists_group_of_apply_group Ψ 1
  have heq : restrictToPermHom G p Ψ = θ₁.1 := Equiv.ext fun k ↦ by
    simpa using (apply_group_eval_at Ψ 1 θ₁ hθ₁ k).symm
  exact heq ▸ θ₁.2

/-- Characterization of `Ψ` on `groupSet G p`. -/
theorem apply_group_eq (Ψ : RepElem G p ≃o RepElem G p) (θ : G) :
    Ψ (.group θ) = .group (⟨restrictToPermHom G p Ψ, mem_G_of_restrictToPermHom Ψ⟩ * θ) := by
  obtain ⟨θ', hθ'⟩ := exists_group_of_apply_group Ψ θ
  rw [hθ']
  congr 1
  exact Subtype.ext (Equiv.ext fun k ↦ apply_group_eval_at Ψ θ θ' hθ' k)

/-- Characterization of `Ψ` on `restrictSet G p`. -/
theorem apply_restrict_eq (Ψ : RepElem G p ≃o RepElem G p) (B : ↥p.1)
    (μ : ↥(restrictedSet G B.1)) (j : ↥B.1) :
    Ψ (.restrict B μ j) =
      .restrict B (phiRestrict ⟨restrictToPermHom G p Ψ, mem_G_of_restrictToPermHom Ψ⟩ μ) j := by
  let σ : G := ⟨restrictToPermHom G p Ψ, mem_G_of_restrictToPermHom Ψ⟩
  obtain ⟨θ₀, hθ₀, hμ⟩ := mem_restrictedSet_iff.mp μ.2
  have hμeq : μ.1 = restrictToBlock B.1 θ₀ :=
    funext fun x ↦ (hμ x).trans (restrictToBlock_apply B.1 θ₀ x).symm
  obtain ⟨ν, hν⟩ := exists_restrict_same_block_of_apply Ψ B μ j
  have hlt : (RepElem.group (σ * ⟨θ₀, hθ₀⟩) : RepElem G p) < .restrict B ν j := by
    rw [← apply_group_eq Ψ ⟨θ₀, hθ₀⟩, ← hν, Ψ.lt_iff_lt]
    simp [hμeq]
  have hνeq : ν.1 = restrictToBlock B.1 (σ * ⟨θ₀, hθ₀⟩).1 :=
    (repElem_group_lt_restrict_iff _ _ _ _).mp hlt
  have hsub : ν = phiRestrict σ μ := Subtype.ext (funext fun x ↦ by
    rw [hνeq, restrictToBlock_apply, phiRestrict_apply, hμ x]; rfl)
  exact hν.trans (congrArg (fun ν' ↦ RepElem.restrict B ν' j) hsub)

/-- Every order automorphism `Ψ` of `RepElem G p` equals `Φ_σ` for `σ = Ψ|_T`. -/
theorem eq_phiHom_of_orderIso (Ψ : RepElem G p ≃o RepElem G p) :
    Ψ = phiHom G p ⟨restrictToPermHom G p Ψ, mem_G_of_restrictToPermHom Ψ⟩ := by
  let σ : G := ⟨restrictToPermHom G p Ψ, mem_G_of_restrictToPermHom Ψ⟩
  ext x
  rcases x with a | θ | ⟨B, μ, j⟩ | t
  · exact (apply_fence_eq Ψ a).trans (phiHom_fence σ a).symm
  · exact (apply_group_eq Ψ θ).trans (phiHom_group σ θ).symm
  · exact (apply_restrict_eq Ψ B μ j).trans (phiHom_restrict σ B μ j).symm
  · exact (restrictToPermHom_apply_dom Ψ t).trans (phiHom_dom σ t).symm

end Uniqueness

section MainTheorem

/-- Theorem `repwithblocks` (`main.tex:706-721`): for any subgroup `G ≤ Equiv.Perm (Fin n)` and
partition `p : Setoid.Partitions (Fin n)`, restriction `Ψ ↦ Ψ|_T` gives a group isomorphism
`(RepElem G p ≃o RepElem G p) ≃* G`. -/
noncomputable def repWithBlocksEquiv {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (p : Setoid.Partitions (Fin n)) : (RepElem G p ≃o RepElem G p) ≃* G where
  toFun Ψ := ⟨restrictToPermHom G p Ψ, mem_G_of_restrictToPermHom Ψ⟩
  invFun := phiHom G p
  left_inv Ψ := (eq_phiHom_of_orderIso Ψ).symm
  right_inv σ := Subtype.ext (restrictToPermHom_phiHom σ)
  map_mul' Ψ₁ Ψ₂ := Subtype.ext (map_mul (restrictToPermHom G p) Ψ₁ Ψ₂)

@[simp] theorem repWithBlocksEquiv_coe {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {p : Setoid.Partitions (Fin n)} (Ψ : RepElem G p ≃o RepElem G p) :
    (repWithBlocksEquiv G p Ψ : Equiv.Perm (Fin n)) = restrictToPermHom G p Ψ := by rfl

theorem repWithBlocksEquiv_apply_dom {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {p : Setoid.Partitions (Fin n)} (Ψ : RepElem G p ≃o RepElem G p) (t : Fin n) :
    Ψ (.dom t) = .dom ((repWithBlocksEquiv G p Ψ).1 t) :=
  restrictToPermHom_apply_dom Ψ t

@[simp] theorem repWithBlocksEquiv_symm_apply {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {p : Setoid.Partitions (Fin n)} (σ : G) :
    (repWithBlocksEquiv G p).symm σ = phiHom G p σ := by rfl

theorem repWithBlocksEquiv_symm {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (p : Setoid.Partitions (Fin n)) :
    ((repWithBlocksEquiv G p).symm : G →* (RepElem G p ≃o RepElem G p)) = phiHom G p :=
  MonoidHom.ext fun _ ↦ rfl

@[simp] theorem repWithBlocksEquiv_phiHom {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {p : Setoid.Partitions (Fin n)} (σ : G) :
    repWithBlocksEquiv G p (phiHom G p σ) = σ :=
  Subtype.ext (restrictToPermHom_phiHom σ)

/-- Specialization of Theorem `repwithblocks` to an `InvariantBlockSystem G`. -/
noncomputable def invariantBlockSystemRepEquiv {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : InvariantBlockSystem G) :
    (RepElem G ℬ.toPartitions ≃o RepElem G ℬ.toPartitions) ≃* G :=
  repWithBlocksEquiv G ℬ.toPartitions

theorem invariantBlockSystemRepEquiv_def {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : InvariantBlockSystem G) :
    invariantBlockSystemRepEquiv ℬ = repWithBlocksEquiv G ℬ.toPartitions := by rfl

@[simp] theorem invariantBlockSystemRepEquiv_coe {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : InvariantBlockSystem G) (Ψ : RepElem G ℬ.toPartitions ≃o RepElem G ℬ.toPartitions) :
    (invariantBlockSystemRepEquiv ℬ Ψ : Equiv.Perm (Fin n)) =
      restrictToPermHom G ℬ.toPartitions Ψ := by rfl

theorem invariantBlockSystemRepEquiv_apply_dom {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : InvariantBlockSystem G) (Ψ : RepElem G ℬ.toPartitions ≃o RepElem G ℬ.toPartitions)
    (t : Fin n) : Ψ (.dom t) = .dom ((invariantBlockSystemRepEquiv ℬ Ψ).1 t) :=
  repWithBlocksEquiv_apply_dom Ψ t

@[simp] theorem invariantBlockSystemRepEquiv_symm_apply {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))} (ℬ : InvariantBlockSystem G) (σ : G) :
    (invariantBlockSystemRepEquiv ℬ).symm σ = phiHom G ℬ.toPartitions σ := by rfl

/-- Specialization of Theorem `repwithblocks` to a `BlockPartition G`. -/
noncomputable def blockPartitionRepEquiv {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : BlockPartition G) :
    (RepElem G ℬ.toInvariantBlockSystem.toPartitions ≃o
      RepElem G ℬ.toInvariantBlockSystem.toPartitions) ≃* G :=
  repWithBlocksEquiv G ℬ.toInvariantBlockSystem.toPartitions

theorem blockPartitionRepEquiv_def {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : BlockPartition G) :
    blockPartitionRepEquiv ℬ =
      repWithBlocksEquiv G ℬ.toInvariantBlockSystem.toPartitions := by rfl

@[simp] theorem blockPartitionRepEquiv_coe {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : BlockPartition G)
    (Ψ : RepElem G ℬ.toInvariantBlockSystem.toPartitions ≃o
      RepElem G ℬ.toInvariantBlockSystem.toPartitions) :
    (blockPartitionRepEquiv ℬ Ψ : Equiv.Perm (Fin n)) =
      restrictToPermHom G ℬ.toInvariantBlockSystem.toPartitions Ψ := by rfl

theorem blockPartitionRepEquiv_apply_dom {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (ℬ : BlockPartition G)
    (Ψ : RepElem G ℬ.toInvariantBlockSystem.toPartitions ≃o
      RepElem G ℬ.toInvariantBlockSystem.toPartitions)
    (t : Fin n) : Ψ (.dom t) = .dom ((blockPartitionRepEquiv ℬ Ψ).1 t) :=
  repWithBlocksEquiv_apply_dom Ψ t

@[simp] theorem blockPartitionRepEquiv_symm_apply {n : ℕ}
    {G : Subgroup (Equiv.Perm (Fin n))} (ℬ : BlockPartition G) (σ : G) :
    (blockPartitionRepEquiv ℬ).symm σ =
      phiHom G ℬ.toInvariantBlockSystem.toPartitions σ := by rfl

end MainTheorem

end Papers.arxiv_2308_10394
