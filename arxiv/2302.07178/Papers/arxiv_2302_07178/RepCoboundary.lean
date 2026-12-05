module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanshan Liu, Liangyun Chen, "Deformations
   and abelian extensions of compatible pre-Lie algebras", arXiv:2302.07178,
   https://arxiv.org/abs/2302.07178v1, DOI: https://doi.org/10.1016/j.geomphys.2024.105335.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07178.HorizontalLift

/-!
# Pre-Lie Representation Coboundary Operator

This module constructs the pre-Lie representation coboundary operator
`∂_{π + ρ + μ} : PreLie.PreLieCochain R g V p →ₗ[R] PreLie.PreLieCochain R g V (p + 1)`
via the Matsushima--Nijenhuis bracket on `g × V`, and proves its explicit alternating-sum
formula (`preLieRepCoboundary_apply`) and low-degree specializations
(`preLieRepCoboundary_zero_apply`,
`preLieRepCoboundary_one_apply`).

## Main declarations

- `Papers.arxiv_2302_07178.preLieRepCoboundary`,
  `Papers.arxiv_2302_07178.preLieRepCoboundary_eval`,
  `Papers.arxiv_2302_07178.removeTwo`,
  `Papers.arxiv_2302_07178.preLieRepCoboundary_apply`,
  `Papers.arxiv_2302_07178.preLieRepCoboundary_zero_apply`,
  `Papers.arxiv_2302_07178.preLieRepCoboundary_one_apply`.

## Source correspondence

- `main.tex`, Section 4.1 (`lines 853–905`):
  - Pre-Lie representation coboundary `∂_{π + ρ + μ}`: `preLieRepCoboundary`,
    `preLieRepCoboundary_apply`, `preLieRepCoboundary_zero_apply`, `preLieRepCoboundary_one_apply`.
-/

public section

namespace Papers.arxiv_2302_07178

section FinHelpers

/-- Partial inverse of `Fin.succAbove p` for `j ≠ p`. -/
@[expose] def predAboveOfNe {n : ℕ} (p j : Fin (n + 1)) (h : j ≠ p) : Fin n :=
  if hlt : j < p then ⟨j.1, by omega⟩
  else ⟨j.1 - 1, by
    have : (p : ℕ) < (j : ℕ) := Fin.lt_def.mp (lt_of_le_of_ne (not_lt.mp hlt) h.symm)
    omega⟩

/-- Right inverse property of `predAboveOfNe` under `Fin.succAbove`. -/
lemma succAbove_predAboveOfNe {n : ℕ} {p j : Fin (n + 1)} (h : j ≠ p) :
    p.succAbove (predAboveOfNe p j h) = j := by
  dsimp only [predAboveOfNe]
  split_ifs with hlt
  · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
  · have hlt' : (p : ℕ) < (j : ℕ) := Fin.lt_def.mp (lt_of_le_of_ne (not_lt.mp hlt) h.symm)
    have hle : p ≤ Fin.castSucc ⟨j.1 - 1, by omega⟩ := by
      rw [Fin.le_def]; change (p : ℕ) ≤ j.1 - 1; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    ext; simp; omega

/-- Left inverse property of `predAboveOfNe` under `Fin.succAbove`. -/
lemma predAboveOfNe_succAbove {n : ℕ} (p : Fin (n + 1)) (k : Fin n) :
    predAboveOfNe p (p.succAbove k) (Fin.succAbove_ne p k) = k := by
  dsimp only [predAboveOfNe]
  by_cases h : k.castSucc < p
  · have hs := Fin.succAbove_of_castSucc_lt p k h
    have hlt : p.succAbove k < p := hs ▸ h
    simp only [hlt, ↓reduceDIte]
    ext; simp [hs]
  · have hge : p ≤ k.castSucc := not_lt.mp h
    have hs := Fin.succAbove_of_le_castSucc p k hge
    have hlt : ¬p.succAbove k < p := by
      rw [hs, not_lt]
      exact le_trans hge (Fin.castSucc_le_succ k)
    simp only [hlt, ↓reduceDIte]
    ext; simp [hs]

/-- Order equivalence for `predAboveOfNe`. -/
lemma predAboveOfNe_lt_iff {n : ℕ} {p u v : Fin (n + 1)} (hu : u ≠ p) (hv : v ≠ p) :
    predAboveOfNe p u hu < predAboveOfNe p v hv ↔ u < v := by
  have hu' := succAbove_predAboveOfNe hu
  have hv' := succAbove_predAboveOfNe hv
  constructor
  · intro h
    rw [← hu', ← hv']
    exact Fin.strictMono_succAbove p h
  · intro h
    by_contra hle
    exact (not_le.mpr h)
      (by rw [← hu', ← hv']; exact (Fin.strictMono_succAbove p).monotone (not_lt.mp hle))

/-- Totalized predecessor-above map on `Fin (n + 2)` matching `predAboveOfNe` when `j ≠ p`. -/
@[expose] def predAboveFin {n : ℕ} (p j : Fin (n + 2)) : Fin (n + 1) :=
  if h : j < p then
    ⟨j.1, Nat.lt_of_lt_of_le (Fin.lt_def.mp h) (Nat.le_of_lt_succ p.isLt)⟩
  else ⟨j.1 - 1, by have := j.isLt; omega⟩

/-- `predAboveFin` equals `predAboveOfNe` away from `p`. -/
lemma predAboveFin_eq_of_ne {n : ℕ} {p j : Fin (n + 2)} (h : j ≠ p) :
    predAboveFin p j = predAboveOfNe p j h :=
  rfl

/-- Left inverse property of `predAboveFin` under `Fin.succAbove`. -/
lemma predAboveFin_succAbove {n : ℕ} (p : Fin (n + 2)) (k : Fin (n + 1)) :
    predAboveFin p (p.succAbove k) = k := by
  rw [predAboveFin_eq_of_ne (Fin.succAbove_ne p k), predAboveOfNe_succAbove]

/-- Right inverse property of `predAboveFin` under `Fin.succAbove` when `j ≠ p`. -/
lemma succAbove_predAboveFin {n : ℕ} {p j : Fin (n + 2)} (h : j ≠ p) :
    p.succAbove (predAboveFin p j) = j := by
  rw [predAboveFin_eq_of_ne h, succAbove_predAboveOfNe]

/-- Values of `predAboveFin` on an ordered pair `i < j`. -/
lemma predAbove_lt_eq {n : ℕ} (i j : Fin (n + 2)) (hij : i < j) :
    predAboveFin i j = ⟨(j : ℕ) - 1, by omega⟩ ∧
    predAboveFin j i = ⟨(i : ℕ), Nat.lt_of_lt_of_le (Fin.lt_def.mp hij)
      (Nat.le_of_lt_succ j.isLt)⟩ := by
  refine ⟨?_, ?_⟩
  · dsimp only [predAboveFin]
    rw [dite_eq_right (not_lt.mpr hij.le)]
  · dsimp only [predAboveFin]
    rw [dite_eq_left hij]

/-- Delete two indices `i < j` from `xs : Fin (p + 2) → g`, yielding a `p`-tuple. -/
@[expose] def removeTwo {g : Type*} {p : ℕ} (xs : Fin (p + 2) → g) (i j : Fin (p + 2))
    (hij : i < j) : Fin p → g :=
  fun k ↦ xs (Fin.succAbove i (Fin.succAbove ⟨(j : ℕ) - 1, by omega⟩ k))

/-- Pointwise evaluation of `removeTwo`. -/
@[simp, grind =]
theorem removeTwo_apply {g : Type*} {p : ℕ} (xs : Fin (p + 2) → g) (i j : Fin (p + 2))
    (hij : i < j) (k : Fin p) :
    removeTwo xs i j hij k =
      xs (Fin.succAbove i (Fin.succAbove ⟨(j : ℕ) - 1, by omega⟩ k)) :=
  rfl

/-- Index map deleting two positions `i < j` from `Fin (p + 2)`. -/
@[expose] def removeTwoIdx {p : ℕ} (i j : Fin (p + 2)) (hij : i < j) (k : Fin p) : Fin (p + 2) :=
  Fin.succAbove i (Fin.succAbove ⟨(j : ℕ) - 1, by omega⟩ k)

/-- Pointwise evaluation of `removeTwoIdx`. -/
@[simp, grind =]
theorem removeTwoIdx_apply {p : ℕ} (i j : Fin (p + 2)) (hij : i < j) (k : Fin p) :
    removeTwoIdx i j hij k =
      Fin.succAbove i (Fin.succAbove ⟨(j : ℕ) - 1, by omega⟩ k) :=
  rfl

/-- Strict monotonicity of `removeTwoIdx`. -/
lemma removeTwoIdx_strictMono {p : ℕ} (i j : Fin (p + 2)) (hij : i < j) :
    StrictMono (removeTwoIdx i j hij) :=
  (Fin.strictMono_succAbove i).comp (Fin.strictMono_succAbove _)

/-- Range characterization of `removeTwoIdx`. -/
lemma range_removeTwoIdx {p : ℕ} (i j : Fin (p + 2)) (hij : i < j) :
    Set.range (removeTwoIdx i j hij) = {x : Fin (p + 2) | x ≠ i ∧ x ≠ j} := by
  let j' : Fin (p + 1) := ⟨(j : ℕ) - 1, by omega⟩
  have hj' : i.succAbove j' = j := by
    have hij' : (i : ℕ) ≤ j'.1 := by rw [Fin.lt_def] at hij; dsimp [j']; omega
    have hle : i ≤ j'.castSucc := Fin.le_def.mpr hij'
    rw [Fin.succAbove_of_le_castSucc i j' hle]
    ext; simp [j']; omega
  ext x; simp only [removeTwoIdx, Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨hk ▸ Fin.succAbove_ne i _, fun hxj ↦ ?_⟩, fun ⟨hxi, hxj⟩ ↦ ?_⟩
  · rw [← hj'] at hxj
    exact Fin.succAbove_ne j' k (Fin.succAbove_right_injective (hk.trans hxj))
  · have h1 : predAboveOfNe i x hxi ≠ j' :=
      fun h ↦ hxj (by rw [← hj', ← h, succAbove_predAboveOfNe hxi])
    exact ⟨predAboveOfNe j' (predAboveOfNe i x hxi) h1,
      by rw [succAbove_predAboveOfNe h1, succAbove_predAboveOfNe hxi]⟩

/-- Pairwise off-diagonal double sum over `Fin n` grouped by `i < j`. -/
lemma sum_fin_offdiag_eq_lt {n : ℕ} {M : Type*} [AddCommGroup M] (F : Fin n → Fin n → M) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ i), F i j) =
      ∑ i : Fin n, ∑ j : Fin n, if _ : i < j then F i j + F j i else 0 := by
  have h1 : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≠ i), F i j) =
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), F i j) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), F i j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ i < j)
        (Finset.univ.filter fun j : Fin n ↦ j < i) :=
      Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ lt_asymm h1 h2
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun h ↦ lt_or_gt_of_ne h.symm, fun h ↦ h.elim ne_of_gt ne_of_lt⟩
  have h2 : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), F i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), F j i := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun x ↦ ⟨x.2, x.1⟩)
      (fun x hx ↦ by
        rw [Finset.mem_sigma, Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, hx.2.2⟩)
      (fun x₁ _ x₂ _ h ↦ by cases x₁; cases x₂; cases h; rfl)
      (fun y hy ↦ by
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hy
        exact ⟨⟨y.2, y.1⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
          ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2.2⟩⟩), rfl⟩)
      (fun _ _ ↦ rfl)
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ i < j)]
  have hz : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬i < j),
      if _ : i < j then F i j + F j i else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ dite_eq_right (Finset.mem_filter.mp hj).2
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ dite_eq_left (Finset.mem_filter.mp hj).2

/-- Reindex a double sum over `i < j` with `dite` guard into a sum over the ordered-pair
subtype `{ij : Fin n × Fin n // ij.1 < ij.2}`. -/
lemma sum_lt_dite_eq_subtype {n : ℕ} {M : Type*} [AddCommGroup M]
    (G : ∀ i j : Fin n, i < j → M) :
    (∑ i : Fin n, ∑ j : Fin n, if hij : i < j then G i j hij else 0) =
      ∑ t : {ij : Fin n × Fin n // ij.1 < ij.2}, G t.1.1 t.1.2 t.2 := by
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n, if hij : i < j then G i j hij else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          if hij : i < j then G i j hij else 0 := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ i < j)]
    have hz : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬i < j),
        if hij : i < j then G i j hij else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ dite_eq_right (Finset.mem_filter.mp hj).2
    rw [hz, add_zero]
  simp_rw [hrow]
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_nbij (fun t ↦ (⟨t.1.1, t.1.2⟩ : Σ _ : Fin n, Fin n))
    (fun t _ ↦ Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩⟩)
    (fun t₁ _ t₂ _ h ↦ by
      rcases t₁ with ⟨⟨a₁, b₁⟩, h₁⟩; rcases t₂ with ⟨⟨a₂, b₂⟩, h₂⟩
      cases h; rfl)
    (fun x hx ↦ by
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hx
      exact ⟨⟨(x.1, x.2), hx.2.2⟩, Finset.mem_univ _, rfl⟩)
    (fun t _ ↦ (dite_eq_left t.2).symm)

/-- Reindex face-deletion sum over `Fin (n + 1)` as an off-diagonal sum over `Fin (n + 2)`. -/
lemma sum_del1_eq_offdiag {n : ℕ} {M : Type*} [AddCommGroup M]
    (G : Fin (n + 2) → Fin (n + 1) → Fin (n + 2) → M) :
    (∑ i : Fin (n + 2), ∑ k : Fin (n + 1), G i k (Fin.succAbove i k)) =
      ∑ i : Fin (n + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) ↦ j ≠ i),
        G i (predAboveFin i j) j := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_nbij (Fin.succAbove i)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succAbove_ne i k⟩)
    (fun k₁ _ k₂ _ h ↦ Fin.succAbove_right_injective h)
    (fun j hj ↦ ⟨predAboveFin i j, Finset.mem_univ _,
      succAbove_predAboveFin (Finset.mem_filter.mp hj).2⟩)
    (fun k _ ↦ by rw [predAboveFin_succAbove])

/-- Commuting two face deletions at indices `i < j` yields `removeTwo`. -/
lemma del_del_lt_eq_removeTwo {g : Type*} {p : ℕ} (xs : Fin (p + 2) → g) (i j : Fin (p + 2))
    (hij : i < j) :
    (fun k : Fin p ↦ (fun m : Fin (p + 1) ↦ xs (Fin.succAbove i m))
      (Fin.succAbove ⟨(j : ℕ) - 1, by omega⟩ k)) = removeTwo xs i j hij ∧
    (fun k : Fin p ↦ (fun m : Fin (p + 1) ↦ xs (Fin.succAbove j m))
      (Fin.succAbove ⟨(i : ℕ), by omega⟩ k)) = removeTwo xs i j hij := by
  refine ⟨funext fun k ↦ (removeTwo_apply xs i j hij k).symm, funext fun k ↦ congrArg xs ?_⟩
  rw [Fin.lt_def] at hij
  dsimp only [Fin.succAbove]
  split_ifs <;>
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;>
    ext <;> simp <;> omega

end FinHelpers

section CoboundaryAndCohomology
variable {R g V : Type*} [CommRing R] [AddCommGroup g] [Module R g]
  [AddCommGroup V] [Module R V]

private def restrictInlProjSnd : ((g × V) →ₗ[R] (g × V)) →ₗ[R] (g →ₗ[R] V) where
  toFun φ := (LinearMap.snd R g V).comp (φ.comp (LinearMap.inl R g V))
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

private lemma restrictInlProjSnd_apply (φ : (g × V) →ₗ[R] (g × V)) (x : g) :
    restrictInlProjSnd φ x = (φ (x, 0)).2 := rfl

/-- Pre-Lie representation coboundary operator
`∂_{π + ρ + μ} : PreLie.PreLieCochain R g V p →ₗ[R] PreLie.PreLieCochain R g V (p + 1)`
defined via the Matsushima--Nijenhuis bracket with `π + ρ + μ` on `g × V`. -/
def preLieRepCoboundary (mul : g →ₗ[R] g →ₗ[R] g) (ρ μ : g →ₗ[R] Module.End R V) (p : ℕ) :
    PreLie.PreLieCochain R g V p →ₗ[R] PreLie.PreLieCochain R g V (p + 1) where
  toFun f :=
    let br := (-1 : ℤ) ^ p •
      ((PreLie.mnBracket (liftRepBilin mul ρ μ) (liftCochainToV f)).domCongr
        (Nat.add_comm 1 p))
    ⟨restrictInlProjSnd.compAlternatingMap (br.toAlt.compLinearMap (LinearMap.inl R g V))⟩
  map_add' f₁ f₂ := by
    refine PreLie.PreLieCochain.ext fun xs z ↦ ?_
    simp only [PreLie.PreLieCochain.apply_mk, LinearMap.compAlternatingMap_apply,
      restrictInlProjSnd_apply, AlternatingMap.compLinearMap_apply, LinearMap.inl_apply,
      ← PreLie.PreLieCochain.apply_def, PreLie.PreLieCochain.zsmul_apply,
      PreLie.PreLieCochain.domCongr_apply, PreLie.mnBracket_def,
      map_add, PreLie.mnCircle_add_left, PreLie.mnCircle_add_right,
      PreLie.PreLieCochain.add_apply, PreLie.PreLieCochain.sub_apply,
      smul_add, smul_sub, Prod.snd_add, Prod.snd_sub, Prod.smul_snd]
    abel
  map_smul' r f := by
    refine PreLie.PreLieCochain.ext fun xs z ↦ ?_
    simp only [PreLie.PreLieCochain.apply_mk, LinearMap.compAlternatingMap_apply,
      restrictInlProjSnd_apply, AlternatingMap.compLinearMap_apply, LinearMap.inl_apply,
      ← PreLie.PreLieCochain.apply_def, PreLie.PreLieCochain.zsmul_apply,
      PreLie.PreLieCochain.domCongr_apply, PreLie.mnBracket_def,
      map_smul, PreLie.mnCircle_smul_left, PreLie.mnCircle_smul_right,
      PreLie.PreLieCochain.smul_apply, PreLie.PreLieCochain.sub_apply,
      smul_sub, Prod.snd_sub, Prod.smul_snd,
      smul_comm ((-1 : ℤ) ^ p) r, smul_comm ((-1 : ℤ) ^ (1 * p)) r,
      RingHom.id_apply]

/-- Definitional evaluation of `preLieRepCoboundary` via `PreLie.mnBracket`. -/
@[simp, grind =]
theorem preLieRepCoboundary_eval (mul : g →ₗ[R] g →ₗ[R] g) (ρ μ : g →ₗ[R] Module.End R V)
    (p : ℕ) (f : PreLie.PreLieCochain R g V p) (xs : Fin (p + 1) → g) (z : g) :
    (preLieRepCoboundary mul ρ μ p f).apply xs z =
      ((-1 : ℤ) ^ p •
        ((PreLie.mnBracket (liftRepBilin mul ρ μ) (liftCochainToV f)).domCongr
          (Nat.add_comm 1 p)).apply (fun i ↦ (xs i, 0)) (z, 0)).2 := by
  dsimp only [preLieRepCoboundary, LinearMap.coe_mk, AddHom.coe_mk]
  rw [PreLie.PreLieCochain.apply_mk, LinearMap.compAlternatingMap_apply,
    restrictInlProjSnd_apply, AlternatingMap.compLinearMap_apply]
  rfl

private def insFrontAux {p : ℕ} (i : Fin (p + 1)) : Equiv.Perm (Fin (p + 1)) where
  toFun k := if hk : (k : ℕ) = 0 then i else Fin.succAbove i ⟨(k : ℕ) - 1, by omega⟩
  invFun x := if hx : x = i then 0 else ⟨(predAboveOfNe i x hx : ℕ) + 1, by omega⟩
  left_inv k := by
    by_cases hk : (k : ℕ) = 0
    · have hk0 : k = 0 := Fin.ext hk; subst hk0; simp
    · have hne : Fin.succAbove i ⟨(k : ℕ) - 1, by omega⟩ ≠ i := Fin.succAbove_ne i _
      simp only [hk, ↓reduceDIte, hne, predAboveOfNe_succAbove]
      ext; simp; omega
  right_inv x := by
    by_cases hx : x = i
    · subst hx; simp
    · simp only [hx, ↓reduceDIte]
      have hne : ((predAboveOfNe i x hx : ℕ) + 1) ≠ 0 := Nat.succ_ne_zero _
      simp only [hne, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, succAbove_predAboveOfNe hx]

private def insFront {p : ℕ} (i : Fin (p + 1)) : Equiv.Perm (Fin (1 + p)) :=
  Equiv.permCongr (finCongr (Nat.add_comm p 1)) (insFrontAux i)

private lemma insFront_zero {p : ℕ} (i : Fin (p + 1)) :
    insFront i 0 = finCongr (Nat.add_comm p 1) i := by
  simp [insFront, Equiv.permCongr_apply, insFrontAux]

private lemma insFront_natAdd {p : ℕ} (i : Fin (p + 1)) (j : Fin p) :
    insFront i (Fin.natAdd 1 j) = finCongr (Nat.add_comm p 1) (Fin.succAbove i j) := by
  have hj : (finCongr (Nat.add_comm p 1)).symm (Fin.natAdd 1 j) =
      ⟨1 + (j : ℕ), by omega⟩ := by ext; simp; omega
  have hne : 1 + (j : ℕ) ≠ 0 := by omega
  simp only [insFront, Equiv.permCongr_apply, hj]
  congr 1
  dsimp only [insFrontAux, Equiv.coe_fn_mk]
  rw [dite_eq_right hne]
  congr 1; ext; simp

private lemma insFrontAux_sign {p : ℕ} (i : Fin (p + 1)) :
    Equiv.Perm.sign (insFrontAux i) = (-1 : ℤ) ^ (i : ℕ) := by
  induction i using Fin.induction with
  | zero =>
    have h1 : insFrontAux (0 : Fin (p + 1)) = 1 := by
      refine Equiv.Perm.ext fun k ↦ ?_
      by_cases hk : (k : ℕ) = 0
      · have hk0 : k = 0 := Fin.ext hk; subst hk0; simp [insFrontAux]
      · dsimp only [insFrontAux, Equiv.coe_fn_mk]
        rw [dite_eq_right hk, Fin.succAbove_of_le_castSucc _ _ (Fin.zero_le _)]
        ext; simp; omega
    rw [h1, Equiv.Perm.sign_one, Units.val_one, Fin.val_zero, pow_zero]
  | succ i ih =>
    have hstep : insFrontAux i.succ = Equiv.swap i.castSucc i.succ * insFrontAux i.castSucc := by
      refine Equiv.Perm.ext fun k ↦ ?_
      simp only [insFrontAux, Equiv.coe_fn_mk, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      by_cases hk : (k : ℕ) = 0
      · simp [hk]
      · simp only [hk, ↓reduceDIte, Fin.succAbove]
        split_ifs <;> simp_all [Fin.ext_iff, Fin.lt_def] <;> omega
    rw [hstep, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (Fin.castSucc_lt_succ (i := i)).ne,
      Units.val_mul, Units.val_neg, Units.val_one, ih, Fin.val_castSucc, Fin.val_succ, pow_succ']

private lemma insFront_sign {p : ℕ} (i : Fin (p + 1)) :
    Equiv.Perm.sign (insFront i) = (-1 : ℤ) ^ (i : ℕ) := by
  rw [insFront, Equiv.Perm.sign_permCongr, insFrontAux_sign]

private lemma unshuffle2_one_left_sum {M : Type*} [AddCommGroup M] (p : ℕ)
    (F : Equiv.Perm (Fin (1 + p)) → M) :
    (∑ σ ∈ PreLie.unshuffle2Finset 1 p, F σ) = ∑ i : Fin (p + 1), F (insFront i) := by
  have hunique : ∀ σ ∈ PreLie.unshuffle2Finset 1 p,
      σ = insFront (finCongr (Nat.add_comm 1 p) (σ 0)) := by
    intro σ hσ
    rw [PreLie.mem_unshuffle2Finset_iff, PreLie.isUnshuffle2_def] at hσ
    have hrange : Set.range (fun j : Fin p ↦ finCongr (Nat.add_comm 1 p) (σ (Fin.natAdd 1 j))) =
        {x : Fin (p + 1) | x ≠ finCongr (Nat.add_comm 1 p) (σ 0)} := by
      ext x; simp only [Set.mem_range, Set.mem_ofPred_eq]
      refine ⟨fun ⟨j, hj⟩ h0 ↦ ?_, fun hx ↦ ?_⟩
      · have hne : σ (Fin.natAdd 1 j) = σ 0 :=
          (finCongr (Nat.add_comm 1 p)).injective (hj.trans h0)
        have hval := congrArg Fin.val (σ.injective hne)
        simp at hval
      · have h0 : σ.symm ((finCongr (Nat.add_comm 1 p)).symm x) ≠ 0 := fun h ↦
          hx (by
            rw [← h, Equiv.apply_symm_apply]
            exact (finCongr (Nat.add_comm 1 p)).apply_symm_apply x)
        have hpos : 0 < (σ.symm ((finCongr (Nat.add_comm 1 p)).symm x) : ℕ) :=
          Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h)
        have hlt : (σ.symm ((finCongr (Nat.add_comm 1 p)).symm x) : ℕ) < 1 + p :=
          (σ.symm ((finCongr (Nat.add_comm 1 p)).symm x)).isLt
        refine ⟨⟨(σ.symm ((finCongr (Nat.add_comm 1 p)).symm x) : ℕ) - 1, by omega⟩, ?_⟩
        have hidx : Fin.natAdd 1 ⟨(σ.symm ((finCongr (Nat.add_comm 1 p)).symm x) : ℕ) - 1,
            by omega⟩ = σ.symm ((finCongr (Nat.add_comm 1 p)).symm x) := by
          ext; simp only [Fin.val_natAdd]; omega
        rw [hidx, Equiv.apply_symm_apply]
        exact (finCongr (Nat.add_comm 1 p)).apply_symm_apply x
    have hs' : StrictMono (fun j : Fin p ↦ finCongr (Nat.add_comm 1 p) (σ (Fin.natAdd 1 j))) :=
      fun a b hab ↦ Fin.lt_def.mpr (Fin.lt_def.mp (hσ.2 hab))
    have htail : (fun j : Fin p ↦ finCongr (Nat.add_comm 1 p) (σ (Fin.natAdd 1 j))) =
        Fin.succAbove (finCongr (Nat.add_comm 1 p) (σ 0)) :=
      (StrictMono.range_inj_of_wellFoundedLT hs'
        (Fin.strictMono_succAbove _)).mp (by rw [hrange, Fin.range_succAbove]; rfl)
    refine Equiv.Perm.ext fun k ↦ ?_
    by_cases hk : (k : ℕ) = 0
    · have hk0 : k = 0 := Fin.ext hk; subst hk0
      rw [insFront_zero]; simp
    · let j : Fin p := ⟨(k : ℕ) - 1, by omega⟩
      have hkj : Fin.natAdd 1 j = k := by ext; simp [j]; omega
      rw [← hkj, insFront_natAdd]
      exact (finCongr (Nat.add_comm 1 p)).injective (by
        have hcongr := congrFun htail j
        rw [hcongr]
        exact Fin.ext rfl)
  refine Finset.sum_nbij (fun σ ↦ finCongr (Nat.add_comm 1 p) (σ 0))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun σ₁ h₁ σ₂ h₂ heq ↦ by dsimp only at heq; rw [hunique σ₁ h₁, hunique σ₂ h₂, heq])
    (fun i _ ↦ ⟨insFront i, ?_, by simp [insFront_zero]⟩)
    (fun σ hσ ↦ by rw [← hunique σ hσ])
  rw [Finset.mem_coe, PreLie.mem_unshuffle2Finset_iff, PreLie.isUnshuffle2_def]
  refine ⟨fun a b hab ↦ by omega, fun a b hab ↦ ?_⟩
  dsimp only
  rw [insFront_natAdd, insFront_natAdd, Fin.lt_def]
  exact Fin.lt_def.mp ((Fin.strictMono_succAbove i) hab)

private def liftTailPerm {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (1 + m)) where
  toFun k := if hk : (k : ℕ) = 0 then 0 else Fin.natAdd 1 (τ ⟨(k : ℕ) - 1, by omega⟩)
  invFun k := if hk : (k : ℕ) = 0 then 0 else Fin.natAdd 1 (τ.symm ⟨(k : ℕ) - 1, by omega⟩)
  left_inv k := by
    by_cases hk : (k : ℕ) = 0
    · have hk0 : k = 0 := Fin.ext hk; subst hk0; simp
    · simp only [hk, ↓reduceDIte, Fin.val_natAdd, Nat.add_eq_zero_iff, one_ne_zero, false_and,
        Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]; ext; simp; omega
  right_inv k := by
    by_cases hk : (k : ℕ) = 0
    · have hk0 : k = 0 := Fin.ext hk; subst hk0; simp
    · simp only [hk, ↓reduceDIte, Fin.val_natAdd, Nat.add_eq_zero_iff, one_ne_zero, false_and,
        Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]; ext; simp; omega

private lemma liftTailPerm_sign {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (liftTailPerm τ) = Equiv.Perm.sign τ := by
  let e : Fin m ↪ Fin (1 + m) :=
    ⟨Fin.natAdd 1, fun _ _ h ↦ Fin.ext (by
      have hval := congrArg Fin.val h; simp at hval; omega)⟩
  have he_apply : ∀ a : Fin m, e a = Fin.natAdd 1 a := fun _ ↦ rfl
  have hvia : liftTailPerm τ = Equiv.Perm.viaFintypeEmbedding τ e := by
    refine Equiv.Perm.ext fun k ↦ ?_
    by_cases hk : (k : ℕ) = 0
    · have hk0 : k = 0 := Fin.ext hk; subst hk0
      have hnot : (0 : Fin (1 + m)) ∉ Set.range e := by
        rintro ⟨a, ha⟩
        rw [he_apply] at ha
        have hval := congrArg Fin.val ha
        simp at hval
      simp [liftTailPerm, Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hnot]
    · let j : Fin m := ⟨(k : ℕ) - 1, by omega⟩
      have hkj : e j = k := by
        rw [he_apply]
        ext
        simp only [Fin.val_natAdd, j]
        omega
      have hj_eq : (⟨(k : ℕ) - 1, by omega⟩ : Fin m) = j := rfl
      calc
        liftTailPerm τ k = Fin.natAdd 1 (τ ⟨(k : ℕ) - 1, by omega⟩) := by
          dsimp only [liftTailPerm, Equiv.coe_fn_mk]
          exact dite_eq_right hk
        _ = e (τ j) := by rw [hj_eq, he_apply]
        _ = Equiv.Perm.viaFintypeEmbedding τ e (e j) :=
          (Equiv.Perm.viaFintypeEmbedding_apply_image τ e j).symm
        _ = Equiv.Perm.viaFintypeEmbedding τ e k := by rw [hkj]
  rw [hvia, Equiv.Perm.viaFintypeEmbedding_sign]

private def insBack {p : ℕ} (i : Fin (p + 1)) : Equiv.Perm (Fin (p + 1)) :=
  Equiv.permCongr (finCongr (Nat.add_comm 1 p)) (insFront i * (insFront (Fin.last p))⁻¹)

private lemma insBack_castAdd {p : ℕ} (i : Fin (p + 1)) (j : Fin p) :
    insBack i (Fin.castAdd 1 j) = Fin.succAbove i j := by
  have hj1 : (finCongr (Nat.add_comm 1 p)).symm (Fin.castAdd 1 j) =
      finCongr (Nat.add_comm p 1) (Fin.succAbove (Fin.last p) j) := by
    ext; simp
  have hc : (insFront (Fin.last p))⁻¹ ((finCongr (Nat.add_comm 1 p)).symm (Fin.castAdd 1 j)) =
      Fin.natAdd 1 j := by
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, insFront_natAdd, hj1]
  simp only [insBack, Equiv.permCongr_apply, Equiv.Perm.mul_apply, hc, insFront_natAdd]
  exact (finCongr (Nat.add_comm 1 p)).apply_symm_apply _

private lemma insBack_natAdd {p : ℕ} (i : Fin (p + 1)) :
    insBack i (Fin.natAdd p 0) = i := by
  have hlast : (finCongr (Nat.add_comm 1 p)).symm (Fin.natAdd p 0) =
      finCongr (Nat.add_comm p 1) (Fin.last p) := by
    ext; simp
  have hc : (insFront (Fin.last p))⁻¹ ((finCongr (Nat.add_comm 1 p)).symm (Fin.natAdd p 0)) =
      0 := by
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, insFront_zero, hlast]
  simp only [insBack, Equiv.permCongr_apply, Equiv.Perm.mul_apply, hc, insFront_zero]
  exact (finCongr (Nat.add_comm 1 p)).apply_symm_apply _

private lemma unshuffle2_one_right_sum {M : Type*} [AddCommGroup M] (p : ℕ)
    (F : Equiv.Perm (Fin (p + 1)) → M) :
    (∑ σ ∈ PreLie.unshuffle2Finset p 1, F σ) = ∑ i : Fin (p + 1), F (insBack i) := by
  have hunique : ∀ σ ∈ PreLie.unshuffle2Finset p 1, σ = insBack (σ (Fin.natAdd p 0)) := by
    intro σ hσ
    rw [PreLie.mem_unshuffle2Finset_iff, PreLie.isUnshuffle2_def] at hσ
    have hrange : Set.range (fun j : Fin p ↦ σ (Fin.castAdd 1 j)) =
        {x : Fin (p + 1) | x ≠ σ (Fin.natAdd p 0)} := by
      ext x; simp only [Set.mem_range, Set.mem_ofPred_eq]
      refine ⟨fun ⟨j, hj⟩ h0 ↦ ?_, fun hx ↦ ?_⟩
      · have hval := congrArg Fin.val (σ.injective (hj.trans h0))
        simp at hval
        have := j.isLt
        omega
      · have h0 : σ.symm x ≠ Fin.natAdd p 0 := fun h ↦ hx (by rw [← h, Equiv.apply_symm_apply])
        have hp : (σ.symm x : ℕ) ≠ p := fun hp ↦ h0 (Fin.ext (by simp [hp]))
        have hlt : (σ.symm x : ℕ) < p + 1 := (σ.symm x).isLt
        refine ⟨⟨(σ.symm x : ℕ), by omega⟩, ?_⟩
        have hidx : Fin.castAdd 1 ⟨(σ.symm x : ℕ), by omega⟩ = σ.symm x := by ext; simp
        rw [hidx, Equiv.apply_symm_apply]
    have hhead : (fun j : Fin p ↦ σ (Fin.castAdd 1 j)) = Fin.succAbove (σ (Fin.natAdd p 0)) :=
      (StrictMono.range_inj_of_wellFoundedLT hσ.1
        (Fin.strictMono_succAbove _)).mp (by rw [hrange, Fin.range_succAbove]; rfl)
    refine Equiv.Perm.ext fun k ↦ ?_
    by_cases hk : (k : ℕ) = p
    · have hkp : k = Fin.natAdd p 0 := by ext; simp [hk]
      rw [hkp, insBack_natAdd]
    · let j : Fin p := ⟨(k : ℕ), by omega⟩
      have hkj : Fin.castAdd 1 j = k := by ext; simp [j]
      rw [← hkj, insBack_castAdd]
      exact congrFun hhead j
  refine Finset.sum_nbij (fun σ ↦ σ (Fin.natAdd p 0)) (fun _ _ ↦ Finset.mem_univ _)
    (fun σ₁ h₁ σ₂ h₂ heq ↦ by dsimp only at heq; rw [hunique σ₁ h₁, hunique σ₂ h₂, heq])
    (fun i _ ↦ ⟨insBack i, ?_, insBack_natAdd i⟩)
    (fun σ hσ ↦ by rw [← hunique σ hσ])
  rw [Finset.mem_coe, PreLie.mem_unshuffle2Finset_iff, PreLie.isUnshuffle2_def]
  refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ by omega⟩
  simpa [insBack_castAdd] using (Fin.strictMono_succAbove i) hab

private def insPairLT {p' : ℕ} (a b : Fin (p' + 2)) (_hab : a < b) :
    Equiv.Perm (Fin (1 + 1 + p')) :=
  let b' : Fin (p' + 1) := ⟨(b : ℕ) - 1, by omega⟩
  Equiv.permCongr (finCongr (by omega : p' + 2 = 1 + 1 + p'))
    (insFrontAux a *
      Equiv.permCongr (finCongr (by omega : 1 + (p' + 1) = p' + 2)) (liftTailPerm (insFrontAux b')))

private lemma insPairLT_zero {p' : ℕ} (a b : Fin (p' + 2)) (hab : a < b) :
    finCongr (by omega : 1 + 1 + p' = p' + 2) (insPairLT a b hab 0) = a := by
  simp [insPairLT, Equiv.permCongr_apply, liftTailPerm, insFrontAux]

private lemma insPairLT_one {p' : ℕ} (a b : Fin (p' + 2)) (hab : a < b) :
    finCongr (by omega : 1 + 1 + p' = p' + 2) (insPairLT a b hab 1) = b := by
  have hb' : a.succAbove ⟨(b : ℕ) - 1, by omega⟩ = b := by
    have hle : a ≤ Fin.castSucc ⟨(b : ℕ) - 1, by omega⟩ := by
      rw [Fin.le_def]; change (a : ℕ) ≤ (b : ℕ) - 1
      have := Fin.lt_def.mp hab; omega
    rw [Fin.succAbove_of_le_castSucc a _ hle]
    ext; simp; have := Fin.lt_def.mp hab; omega
  have hm1 : 1 < 1 + 1 + p' := by omega
  have hm1' : 1 < 1 + (p' + 1) := by omega
  have h1 : (finCongr (by omega : p' + 2 = 1 + 1 + p')).symm 1 = (1 : Fin (p' + 2)) := by
    ext; simp [Nat.mod_eq_of_lt hm1]
  have h2 : (finCongr (by omega : 1 + (p' + 1) = p' + 2)).symm (1 : Fin (p' + 2)) =
      (1 : Fin (1 + (p' + 1))) := by
    ext; simp [Nat.mod_eq_of_lt hm1']
  have hlt1 : (liftTailPerm (insFrontAux ⟨(b : ℕ) - 1, by omega⟩)) (1 : Fin (1 + (p' + 1))) =
      Fin.natAdd 1 ⟨(b : ℕ) - 1, by omega⟩ := by
    have hne1 : ((1 : Fin (1 + (p' + 1))) : ℕ) ≠ 0 := by simp [Nat.mod_eq_of_lt hm1']
    have hsub : ((1 : Fin (1 + (p' + 1))) : ℕ) - 1 = 0 := by simp [Nat.mod_eq_of_lt hm1']
    dsimp only [liftTailPerm, Equiv.coe_fn_mk]
    rw [dite_eq_right hne1]
    dsimp only [insFrontAux, Equiv.coe_fn_mk]
    rw [dite_eq_left hsub]
  simp only [insPairLT, Equiv.permCongr_apply, Equiv.Perm.mul_apply, h1, h2, hlt1]
  have h3 : (finCongr (by omega : 1 + (p' + 1) = p' + 2))
      (Fin.natAdd 1 ⟨(b : ℕ) - 1, by omega⟩) =
      ⟨1 + ((b : ℕ) - 1), by omega⟩ := by ext; simp
  rw [h3]
  have hne0 : (1 + ((b : ℕ) - 1)) ≠ 0 := by omega
  dsimp only [insFrontAux, Equiv.coe_fn_mk]
  rw [dite_eq_right hne0]
  have hidx : (⟨(1 + ((b : ℕ) - 1)) - 1, by omega⟩ : Fin (p' + 1)) =
      ⟨(b : ℕ) - 1, by omega⟩ := by ext; simp
  rw [hidx, hb']
  exact (finCongr (by omega : 1 + 1 + p' = p' + 2)).apply_symm_apply b

private lemma insPairLT_natAdd {p' : ℕ} (a b : Fin (p' + 2)) (hab : a < b) (k : Fin p') :
    finCongr (by omega : 1 + 1 + p' = p' + 2) (insPairLT a b hab (Fin.natAdd 2 k)) =
      removeTwoIdx a b hab k := by
  have h1 : (finCongr (by omega : p' + 2 = 1 + 1 + p')).symm (Fin.natAdd 2 k) =
      ⟨2 + (k : ℕ), by omega⟩ := by ext; simp; omega
  have h2 : (finCongr (by omega : 1 + (p' + 1) = p' + 2)).symm ⟨2 + (k : ℕ), by omega⟩ =
      ⟨2 + (k : ℕ), by omega⟩ := by ext; simp
  have hne0 : (2 + (k : ℕ)) ≠ 0 := by omega
  have hne0' : (2 + (k : ℕ) - 1) ≠ 0 := by omega
  have hlt : (liftTailPerm (insFrontAux ⟨(b : ℕ) - 1, by omega⟩)) ⟨2 + (k : ℕ), by omega⟩ =
      Fin.natAdd 1 (Fin.succAbove ⟨(b : ℕ) - 1, by omega⟩ k) := by
    dsimp only [liftTailPerm, Equiv.coe_fn_mk]
    rw [dite_eq_right hne0]
    congr 1
    dsimp only [insFrontAux, Equiv.coe_fn_mk]
    rw [dite_eq_right hne0']
    congr 1; ext; simp
  simp only [insPairLT, Equiv.permCongr_apply, Equiv.Perm.mul_apply, h1, h2, hlt]
  have h3 : (finCongr (by omega : 1 + (p' + 1) = p' + 2))
      (Fin.natAdd 1 (Fin.succAbove ⟨(b : ℕ) - 1, by omega⟩ k)) =
      ⟨1 + (Fin.succAbove ⟨(b : ℕ) - 1, by omega⟩ k : ℕ), by omega⟩ := by ext; simp; omega
  rw [h3]
  have hne3 : (1 + (Fin.succAbove ⟨(b : ℕ) - 1, by omega⟩ k : ℕ)) ≠ 0 := by omega
  dsimp only [insFrontAux, Equiv.coe_fn_mk]
  rw [dite_eq_right hne3]
  have hidx : (⟨1 + (Fin.succAbove ⟨(b : ℕ) - 1, by omega⟩ k : ℕ) - 1, by omega⟩ : Fin (p' + 1)) =
      Fin.succAbove ⟨(b : ℕ) - 1, by omega⟩ k := by ext; simp
  rw [hidx]
  exact (finCongr (by omega : 1 + 1 + p' = p' + 2)).apply_symm_apply _

private lemma unshuffle3_one_one_sum {M : Type*} [AddCommGroup M] (p' : ℕ)
    (F : Equiv.Perm (Fin (1 + 1 + p')) → M) :
    (∑ σ ∈ PreLie.unshuffle3Finset 1 1 p', F σ) =
      ∑ i : Fin (p' + 2), ∑ j : Fin (p' + 2),
        if hij : i < j then
          F (insPairLT i j hij) +
            F (insPairLT i j hij * Equiv.swap (0 : Fin (1 + 1 + p')) 1)
        else 0 := by
  let e : Fin (1 + 1 + p') ≃ Fin (p' + 2) := finCongr (by omega)
  let S := {ab : Fin (p' + 2) × Fin (p' + 2) // ab.1 ≠ ab.2}
  have hm1 : 1 < 1 + 1 + p' := by omega
  have hne01 : (0 : Fin (1 + 1 + p')) ≠ 1 := by
    intro h0; have := congrArg Fin.val h0; simp [Nat.mod_eq_of_lt hm1] at this
  let mkP : S → Equiv.Perm (Fin (1 + 1 + p')) := fun ⟨⟨a, b⟩, hab⟩ ↦
    if h : a < b then insPairLT a b h
    else insPairLT b a (lt_of_le_of_ne (not_lt.mp h) hab.symm) *
      Equiv.swap (0 : Fin (1 + 1 + p')) 1
  have hunique : ∀ σ ∈ PreLie.unshuffle3Finset 1 1 p',
      σ = mkP ⟨(e (σ 0), e (σ 1)), fun h ↦ absurd (σ.injective (e.injective h)) hne01⟩ := by
    intro σ hσ
    rw [PreLie.mem_unshuffle3Finset_iff, PreLie.isUnshuffle3_def] at hσ
    have hrange : Set.range (fun k : Fin p' ↦ e (σ (Fin.natAdd 2 k))) =
        {x : Fin (p' + 2) | x ≠ e (σ 0) ∧ x ≠ e (σ 1)} := by
      ext x; simp only [Set.mem_range, Set.mem_ofPred_eq]
      refine ⟨fun ⟨k, hk⟩ ↦ ⟨fun hx0 ↦ ?_, fun hx1 ↦ ?_⟩, fun ⟨hx0, hx1⟩ ↦ ?_⟩
      · have hval := congrArg Fin.val (σ.injective (e.injective (hk.trans hx0)))
        simp at hval
      · have hval := congrArg Fin.val (σ.injective (e.injective (hk.trans hx1)))
        simp [Nat.mod_eq_of_lt hm1] at hval
        omega
      · have hn0 : σ.symm (e.symm x) ≠ 0 :=
          fun h ↦ hx0 (by rw [← h, Equiv.apply_symm_apply]; exact e.apply_symm_apply x)
        have hn1 : σ.symm (e.symm x) ≠ 1 :=
          fun h ↦ hx1 (by rw [← h, Equiv.apply_symm_apply]; exact e.apply_symm_apply x)
        have hge : 2 ≤ (σ.symm (e.symm x) : ℕ) := by
          have h0' : (σ.symm (e.symm x) : ℕ) ≠ 0 := fun h ↦ hn0 (Fin.ext h)
          have h1' : (σ.symm (e.symm x) : ℕ) ≠ 1 :=
            fun h ↦ hn1 (Fin.ext (by simp [Nat.mod_eq_of_lt hm1, h]))
          omega
        have hlt : (σ.symm (e.symm x) : ℕ) < 1 + 1 + p' := (σ.symm (e.symm x)).isLt
        refine ⟨⟨(σ.symm (e.symm x) : ℕ) - 2, by omega⟩, ?_⟩
        have hidx : Fin.natAdd 2 ⟨(σ.symm (e.symm x) : ℕ) - 2, by omega⟩ =
            σ.symm (e.symm x) := by ext; simp; omega
        rw [hidx, Equiv.apply_symm_apply]; exact e.apply_symm_apply x
    have hs1 : StrictMono (fun k : Fin p' ↦ e (σ (Fin.natAdd 2 k))) :=
      fun a b hab ↦ Fin.lt_def.mpr (Fin.lt_def.mp (hσ.2.2 hab))
    by_cases h01 : e (σ 0) < e (σ 1)
    · have hfun : ∀ k : Fin p', e (insPairLT (e (σ 0)) (e (σ 1)) h01 (Fin.natAdd 2 k)) =
          removeTwoIdx (e (σ 0)) (e (σ 1)) h01 k := fun k ↦ by
        dsimp only [e]; exact insPairLT_natAdd _ _ h01 k
      have htail : (fun k : Fin p' ↦ e (σ (Fin.natAdd 2 k))) =
          fun k : Fin p' ↦ e (insPairLT (e (σ 0)) (e (σ 1)) h01 (Fin.natAdd 2 k)) := by
        have hs2 : StrictMono (fun k : Fin p' ↦
            e (insPairLT (e (σ 0)) (e (σ 1)) h01 (Fin.natAdd 2 k))) := by
          intro a b hab; dsimp only; rw [hfun a, hfun b]
          exact removeTwoIdx_strictMono (e (σ 0)) (e (σ 1)) h01 hab
        have hrange2 : Set.range (fun k : Fin p' ↦
            e (insPairLT (e (σ 0)) (e (σ 1)) h01 (Fin.natAdd 2 k))) =
            {x : Fin (p' + 2) | x ≠ e (σ 0) ∧ x ≠ e (σ 1)} := by
          rw [show (fun k : Fin p' ↦ e (insPairLT (e (σ 0)) (e (σ 1)) h01 (Fin.natAdd 2 k))) =
            removeTwoIdx (e (σ 0)) (e (σ 1)) h01 from funext hfun, range_removeTwoIdx]
        exact (StrictMono.range_inj_of_wellFoundedLT hs1 hs2).mp (hrange.trans hrange2.symm)
      dsimp only [mkP]
      rw [dite_eq_left h01]
      refine Equiv.Perm.ext fun idx ↦ ?_
      match idx with
      | ⟨0, _⟩ =>
        have h0eq : (⟨0, by omega⟩ : Fin (1 + 1 + p')) = 0 := rfl
        exact e.injective (by rw [h0eq]; dsimp only [e]; rw [insPairLT_zero])
      | ⟨1, _⟩ =>
        have h1eq : (⟨1, by omega⟩ : Fin (1 + 1 + p')) = 1 := by
          ext; simp [Nat.mod_eq_of_lt hm1]
        exact e.injective (by rw [h1eq]; dsimp only [e]; rw [insPairLT_one])
      | ⟨m + 2, hm⟩ =>
        have hidx : Fin.natAdd 2 ⟨m, by omega⟩ = ⟨m + 2, hm⟩ := by ext; simp; omega
        rw [← hidx]
        exact e.injective (congrFun htail ⟨m, by omega⟩)
    · have h10 : e (σ 1) < e (σ 0) :=
        lt_of_le_of_ne (not_lt.mp h01) (fun h ↦ absurd (σ.injective (e.injective h.symm)) hne01)
      have hne : ∀ k : Fin p', (Fin.natAdd 2 k ≠ (0 : Fin (1 + 1 + p'))) ∧
          (Fin.natAdd 2 k ≠ (1 : Fin (1 + 1 + p'))) := fun k ↦
        ⟨by intro h; have := congrArg Fin.val h; simp at this,
         by intro h; have := congrArg Fin.val h; simp [Nat.mod_eq_of_lt hm1] at this; omega⟩
      have hfun : ∀ k : Fin p',
          e ((insPairLT (e (σ 1)) (e (σ 0)) h10 * Equiv.swap (0 : Fin (1 + 1 + p')) 1)
            (Fin.natAdd 2 k)) = removeTwoIdx (e (σ 1)) (e (σ 0)) h10 k := by
        intro k
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hne k).1 (hne k).2]
        dsimp only [e]; exact insPairLT_natAdd _ _ h10 k
      have htail : (fun k : Fin p' ↦ e (σ (Fin.natAdd 2 k))) =
          fun k : Fin p' ↦ e ((insPairLT (e (σ 1)) (e (σ 0)) h10 *
            Equiv.swap (0 : Fin (1 + 1 + p')) 1) (Fin.natAdd 2 k)) := by
        have hs2 : StrictMono (fun k : Fin p' ↦
            e ((insPairLT (e (σ 1)) (e (σ 0)) h10 *
              Equiv.swap (0 : Fin (1 + 1 + p')) 1) (Fin.natAdd 2 k))) := by
          intro a b hab; dsimp only; rw [hfun a, hfun b]
          exact removeTwoIdx_strictMono (e (σ 1)) (e (σ 0)) h10 hab
        have hrange2 : Set.range (fun k : Fin p' ↦
            e ((insPairLT (e (σ 1)) (e (σ 0)) h10 *
              Equiv.swap (0 : Fin (1 + 1 + p')) 1) (Fin.natAdd 2 k))) =
            {x : Fin (p' + 2) | x ≠ e (σ 0) ∧ x ≠ e (σ 1)} := by
          rw [show (fun k : Fin p' ↦ e ((insPairLT (e (σ 1)) (e (σ 0)) h10 *
            Equiv.swap (0 : Fin (1 + 1 + p')) 1) (Fin.natAdd 2 k))) =
            removeTwoIdx (e (σ 1)) (e (σ 0)) h10 from funext hfun, range_removeTwoIdx]
          ext x; simp [and_comm]
        exact (StrictMono.range_inj_of_wellFoundedLT hs1 hs2).mp (hrange.trans hrange2.symm)
      dsimp only [mkP]
      rw [dite_eq_right h01]
      refine Equiv.Perm.ext fun idx ↦ ?_
      match idx with
      | ⟨0, _⟩ =>
        have h0eq : (⟨0, by omega⟩ : Fin (1 + 1 + p')) = 0 := rfl
        exact e.injective (by
          rw [h0eq, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
          dsimp only [e]; rw [insPairLT_one])
      | ⟨1, _⟩ =>
        have h1eq : (⟨1, by omega⟩ : Fin (1 + 1 + p')) = 1 := by
          ext; simp [Nat.mod_eq_of_lt hm1]
        exact e.injective (by
          rw [h1eq, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
          dsimp only [e]; rw [insPairLT_zero])
      | ⟨m + 2, hm⟩ =>
        have hidx : Fin.natAdd 2 ⟨m, by omega⟩ = ⟨m + 2, hm⟩ := by ext; simp; omega
        rw [← hidx]
        exact e.injective (congrFun htail ⟨m, by omega⟩)
  have hbij : (∑ σ ∈ PreLie.unshuffle3Finset 1 1 p', F σ) = ∑ s : S, F (mkP s) := by
    refine Finset.sum_nbij (fun σ ↦ (⟨(e (σ 0), e (σ 1)),
        fun h ↦ absurd (σ.injective (e.injective h)) hne01⟩ : S))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun σ₁ h₁ σ₂ h₂ heq ↦ by dsimp only at heq; rw [hunique σ₁ h₁, hunique σ₂ h₂, heq])
      (fun s _ ↦ ?_)
      (fun σ hσ ↦ by rw [← hunique σ hσ])
    rcases s with ⟨⟨a, b⟩, hab⟩
    refine ⟨mkP ⟨⟨a, b⟩, hab⟩, ?_, ?_⟩
    · rw [Finset.mem_coe, PreLie.mem_unshuffle3Finset_iff, PreLie.isUnshuffle3_def]
      refine ⟨fun x y hxy ↦ by omega, fun x y hxy ↦ by omega, fun x y hxy ↦ ?_⟩
      have hmono : ∀ (u v : Fin (p' + 2)) (huv : u < v),
          StrictMono (fun k : Fin p' ↦ insPairLT u v huv (Fin.natAdd 2 k)) := by
        intro u v huv k₁ k₂ hk
        have hlt := (removeTwoIdx_strictMono u v huv) hk
        rw [← insPairLT_natAdd u v huv k₁, ← insPairLT_natAdd u v huv k₂] at hlt
        rw [Fin.lt_def]
        exact Fin.lt_def.mp hlt
      dsimp only [mkP]; split_ifs with h
      · exact hmono a b h hxy
      · have h' := lt_of_le_of_ne (not_lt.mp h) hab.symm
        have hne0 : Fin.natAdd 2 x ≠ (0 : Fin (1 + 1 + p')) := by
          intro h0; have := congrArg Fin.val h0; simp at this
        have hne1 : Fin.natAdd 2 x ≠ (1 : Fin (1 + 1 + p')) := by
          intro h0; have := congrArg Fin.val h0; simp [Nat.mod_eq_of_lt hm1] at this; omega
        have hne0' : Fin.natAdd 2 y ≠ (0 : Fin (1 + 1 + p')) := by
          intro h0; have := congrArg Fin.val h0; simp at this
        have hne1' : Fin.natAdd 2 y ≠ (1 : Fin (1 + 1 + p')) := by
          intro h0; have := congrArg Fin.val h0; simp [Nat.mod_eq_of_lt hm1] at this; omega
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne1,
          Equiv.swap_apply_of_ne_of_ne hne0' hne1']
        exact hmono b a h' hxy
    · ext
      · dsimp only [mkP, e]; split_ifs with h
        · rw [insPairLT_zero]
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, insPairLT_one]
      · dsimp only [mkP, e]; split_ifs with h
        · rw [insPairLT_one]
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, insPairLT_zero]
  let P := {ij : Fin (p' + 2) × Fin (p' + 2) // ij.1 < ij.2}
  let ePS : P ⊕ P ≃ S :=
    { toFun := Sum.elim (fun u ↦ ⟨(u.1.1, u.1.2), u.2.ne⟩) (fun u ↦ ⟨(u.1.2, u.1.1), u.2.ne'⟩)
      invFun := fun ⟨⟨a, b⟩, hab⟩ ↦
        if h : a < b then Sum.inl ⟨(a, b), h⟩
        else Sum.inr ⟨(b, a), lt_of_le_of_ne (not_lt.mp h) hab.symm⟩
      left_inv := fun u ↦ by
        rcases u with ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩
        · simp [hab]
        · have hba : ¬b < a := not_lt.mpr hab.le
          simp [hba]
      right_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by dsimp only; split_ifs with h <;> rfl }
  rw [hbij, ← Equiv.sum_comp ePS]
  simp only [Fintype.sum_sum_type, ePS, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, mkP]
  rw [← Finset.sum_add_distrib, sum_lt_dite_eq_subtype]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rcases u with ⟨⟨i, j⟩, hij⟩
  have hji : ¬j < i := not_lt.mpr hij.le
  simp [hij, hji]

private lemma insBack_sign {p : ℕ} (i : Fin (p + 1)) :
    Equiv.Perm.sign (insBack i) = (-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ p := by
  simp only [insBack, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv,
    Units.val_mul, insFront_sign, Fin.val_last]

private lemma insPairLT_sign {p' : ℕ} (a b : Fin (p' + 2)) (hab : a < b) :
    Equiv.Perm.sign (insPairLT a b hab) = -((-1 : ℤ) ^ ((a : ℕ) + (b : ℕ))) := by
  simp only [insPairLT, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_mul, Units.val_mul,
    insFrontAux_sign, liftTailPerm_sign]
  have hb : (b : ℕ) = ((b : ℕ) - 1) + 1 := by
    have := Fin.lt_def.mp hab; omega
  conv_rhs => rw [hb, ← add_assoc, pow_succ, mul_neg_one]
  simp [pow_add]

/-- Explicit coboundary formula for `preLieRepCoboundary mul ρ μ p f`
(`main.tex`, Section 4.1). -/
theorem preLieRepCoboundary_apply (mul : g →ₗ[R] g →ₗ[R] g) (ρ μ : g →ₗ[R] Module.End R V)
    (p : ℕ) (f : PreLie.PreLieCochain R g V p) (xs : Fin (p + 1) → g) (z : g) :
    (preLieRepCoboundary mul ρ μ p f).apply xs z =
      (∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
        ρ (xs i) (f.apply (fun j ↦ xs (Fin.succAbove i j)) z)) +
      (∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
        μ z (f.apply (fun j ↦ xs (Fin.succAbove i j)) (xs i))) -
      (∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
        f.apply (fun j ↦ xs (Fin.succAbove i j)) (mul (xs i) z)) +
      match p with
      | 0 => 0
      | p' + 1 =>
        ∑ i : Fin (p' + 2), ∑ j : Fin (p' + 2),
          if hij : i < j then
            (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) •
              f.apply (Fin.cons (LinearMap.commBracket mul (xs i) (xs j))
                (removeTwo xs i j hij)) z
          else 0 := by
  let xsL : Fin (p + 1) → g × V := fun i ↦ (xs i, 0)
  let zL : g × V := (z, 0)
  let P := liftRepBilin mul ρ μ
  let F := liftCochainToV f
  rw [preLieRepCoboundary_eval, PreLie.PreLieCochain.domCongr_apply, PreLie.mnBracket_apply,
    PreLie.mnCircle_apply, PreLie.PreLieCochain.domCongr_apply, PreLie.mnCircle_apply]
  simp only [Nat.one_mul, Nat.mul_one, Prod.smul_snd, Prod.snd_sub, Prod.snd_add, smul_add,
    smul_sub, ← mul_smul]
  have hsign_sq : (-1 : ℤ) ^ p * (-1 : ℤ) ^ p = 1 := by rw [← pow_add, ← two_mul]; simp
  simp only [hsign_sq, one_zsmul, mul_one]
  have hterm2 : ((PreLie.mnCircle2 P F).apply (xsL ∘ finCongr (Nat.add_comm 1 p)) zL).2 =
      ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
        ρ (xs i) (f.apply (fun j ↦ xs (Fin.succAbove i j)) z) := by
    rw [PreLie.mnCircle2_apply, Prod.snd_sum, unshuffle2_one_left_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hca0 : Fin.castAdd p (0 : Fin 1) = (0 : Fin (1 + p)) := rfl
    have hca_eq : (fun j ↦ (xsL ∘ finCongr (Nat.add_comm 1 p))
        ((insFront i) (Fin.natAdd 1 j))) =
        fun j ↦ (xs (Fin.succAbove i j), (0 : V)) := by
      ext j <;> simp [xsL, insFront_natAdd]
    have h0_eq : (xsL ∘ finCongr (Nat.add_comm 1 p)) ((insFront i) (Fin.castAdd p 0)) =
        (xs i, 0) := by
      simp [xsL, hca0, insFront_zero]
    simp only [P, F, zL, Prod.smul_snd, Units.smul_def, insFront_sign, h0_eq, hca_eq,
      liftCochainToV_apply, liftRepBilin_apply, add_zero, LinearMap.map_zero]
  have hterm1 : (-1 : ℤ) ^ p •
      ((PreLie.mnCircle1 P F).apply (xsL ∘ finCongr (Nat.add_comm 1 p)) zL).2 =
      ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
        μ z (f.apply (fun j ↦ xs (Fin.succAbove i j)) (xs i)) := by
    rw [PreLie.mnCircle1_succ_apply, Prod.snd_sum, Finset.smul_sum]
    let e3 : Equiv.Perm (Fin (p + 1 + 0)) ≃ Equiv.Perm (Fin (p + 1)) :=
      Equiv.permCongr (finCongr (Nat.add_zero (p + 1)))
    have hsum3 : (∑ σ ∈ PreLie.unshuffle3Finset p 1 0,
        (-1 : ℤ) ^ p • (Equiv.Perm.sign σ • P.apply (Fin.cons (α := fun _ ↦ g × V)
          (F.apply
            (fun i ↦ ((xsL ∘ finCongr (Nat.add_comm 1 p)) ∘ finCongr (by omega))
              (σ (Fin.castAdd 0 (Fin.castAdd 1 i))))
            (((xsL ∘ finCongr (Nat.add_comm 1 p)) ∘ finCongr (by omega))
              (σ (Fin.castAdd 0 (Fin.natAdd p 0)))))
          (fun k ↦ ((xsL ∘ finCongr (Nat.add_comm 1 p)) ∘ finCongr (by omega))
            (σ (Fin.natAdd (p + 1) k)))) zL).2) =
        ∑ τ ∈ PreLie.unshuffle2Finset p 1,
          (-1 : ℤ) ^ p • (Equiv.Perm.sign τ • P.apply (Fin.cons (α := fun _ ↦ g × V)
            (F.apply (fun i ↦ xsL (τ (Fin.castAdd 1 i))) (xsL (τ (Fin.natAdd p 0))))
            Fin.elim0) zL).2 := by
      refine Finset.sum_nbij e3 (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ e3.injective h)
        (fun τ hτ ↦ ⟨e3.symm τ, ?_, e3.apply_symm_apply τ⟩) (fun σ _ ↦ ?_)
      · rw [PreLie.mem_unshuffle3Finset_iff, PreLie.isUnshuffle3_def] at hσ
        rw [PreLie.mem_unshuffle2Finset_iff, PreLie.isUnshuffle2_def]
        exact ⟨fun a b hab ↦ Fin.lt_def.mpr (Fin.lt_def.mp (hσ.1 hab)), fun a b hab ↦ by omega⟩
      · rw [Finset.mem_coe, PreLie.mem_unshuffle2Finset_iff, PreLie.isUnshuffle2_def] at hτ
        rw [Finset.mem_coe, PreLie.mem_unshuffle3Finset_iff, PreLie.isUnshuffle3_def]
        exact ⟨fun a b hab ↦ Fin.lt_def.mpr (Fin.lt_def.mp (hτ.1 hab)),
          fun a b hab ↦ by omega, fun a b hab ↦ by omega⟩
      · have harg1 : (fun i ↦ ((xsL ∘ finCongr (Nat.add_comm 1 p)) ∘ finCongr (by omega))
            (σ (Fin.castAdd 0 (Fin.castAdd 1 i)))) =
            fun i ↦ xsL ((e3 σ) (Fin.castAdd 1 i)) := by
          ext i <;> rfl
        have harg2 : ((xsL ∘ finCongr (Nat.add_comm 1 p)) ∘ finCongr (by omega))
            (σ (Fin.castAdd 0 (Fin.natAdd p 0))) =
            xsL ((e3 σ) (Fin.natAdd p 0)) := rfl
        have htail : (fun k ↦ ((xsL ∘ finCongr (Nat.add_comm 1 p)) ∘ finCongr (by omega))
            (σ (Fin.natAdd (p + 1) k))) = Fin.elim0 := Subsingleton.elim _ _
        rw [harg1, harg2, htail, ← Equiv.Perm.sign_permCongr (finCongr (Nat.add_zero (p + 1))) σ]
    rw [hsum3, unshuffle2_one_right_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [P, F, xsL, zL, Prod.smul_snd, Units.smul_def, insBack_sign, ← mul_smul]
    have hp_cancel : (-1 : ℤ) ^ p * ((-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ p) =
        (-1 : ℤ) ^ (i : ℕ) := by
      rw [mul_left_comm, hsign_sq, mul_one]
    rw [hp_cancel]; congr 1
    simp [insBack_castAdd, insBack_natAdd, liftRepBilin_apply, liftCochainToV_apply]
  have hterm4 : (-1 : ℤ) ^ p • ((PreLie.mnCircle2 F P).apply xsL zL).2 =
      ∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) •
        f.apply (fun j ↦ xs (Fin.succAbove i j)) (mul (xs i) z) := by
    rw [PreLie.mnCircle2_apply, Prod.snd_sum, Finset.smul_sum, unshuffle2_one_right_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [P, F, xsL, zL, Prod.smul_snd, Units.smul_def, insBack_sign, ← mul_smul]
    have hp_cancel : (-1 : ℤ) ^ p * ((-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ p) =
        (-1 : ℤ) ^ (i : ℕ) := by
      rw [mul_left_comm, hsign_sq, mul_one]
    rw [hp_cancel]; congr 1
    simp [insBack_castAdd, insBack_natAdd, liftRepBilin_apply, liftCochainToV_apply]
  have hterm3 : ∀ (q : ℕ) (g_c : PreLie.PreLieCochain R g V q) (ys : Fin (q + 1) → g),
      -((PreLie.mnCircle1 (liftCochainToV g_c) P).apply (fun i ↦ (ys i, 0)) zL).2 =
      match q with
      | 0 => 0
      | p' + 1 =>
        ∑ i : Fin (p' + 2), ∑ j : Fin (p' + 2),
          if hij : i < j then
            (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) •
              g_c.apply (Fin.cons (LinearMap.commBracket mul (ys i) (ys j))
                (removeTwo ys i j hij)) z
          else 0 := by
    intro q g_c ys
    cases q with
    | zero => simp [P, PreLie.mnCircle1_zero_left]
    | succ p' =>
      rw [PreLie.mnCircle1_succ_apply, Prod.snd_sum, unshuffle3_one_one_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i < j
      · simp only [hij, ↓reduceDIte]
        have hm1 : 1 < 1 + 1 + p' := by omega
        have hc0 : Fin.castAdd p' (Fin.castAdd 1 (0 : Fin 1)) = (0 : Fin (1 + 1 + p')) := by
          ext; simp
        have hc1 : Fin.castAdd p' (Fin.natAdd 1 (0 : Fin 1)) = (1 : Fin (1 + 1 + p')) := by
          ext; simp [Nat.mod_eq_of_lt hm1]
        have hna : ∀ k : Fin p', Fin.natAdd (1 + 1) k = Fin.natAdd 2 k := fun k ↦ by ext; simp
        have hne01 : (0 : Fin (1 + 1 + p')) ≠ 1 := by
          intro h0
          have := congrArg Fin.val h0
          simp [Nat.mod_eq_of_lt hm1] at this
        have hne20 : ∀ k : Fin p', Fin.natAdd 2 k ≠ (0 : Fin (1 + 1 + p')) := by
          intro k h0; have := congrArg Fin.val h0; simp at this
        have hne21 : ∀ k : Fin p', Fin.natAdd 2 k ≠ (1 : Fin (1 + 1 + p')) := by
          intro k h0; have := congrArg Fin.val h0; simp [Nat.mod_eq_of_lt hm1] at this; omega
        have hsign_gt :
            Equiv.Perm.sign (insPairLT i j hij * Equiv.swap (0 : Fin (1 + 1 + p')) 1) =
              (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) := by
          rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne01, Units.val_mul, Units.val_neg,
            Units.val_one, insPairLT_sign]
          simp
        have h0_lt : finCongr (by omega : 1 + 1 + p' = p' + 2) (insPairLT i j hij 0) = i :=
          insPairLT_zero i j hij
        have h1_lt : finCongr (by omega : 1 + 1 + p' = p' + 2) (insPairLT i j hij 1) = j :=
          insPairLT_one i j hij
        have htail_lt : ∀ k : Fin p',
            finCongr (by omega : 1 + 1 + p' = p' + 2) (insPairLT i j hij (Fin.natAdd 2 k)) =
              removeTwoIdx i j hij k := insPairLT_natAdd i j hij
        have hswap_tail : ∀ k : Fin p',
            Equiv.swap (0 : Fin (1 + 1 + p')) 1 (Fin.natAdd 2 k) = Fin.natAdd 2 k := fun k ↦
          Equiv.swap_apply_of_ne_of_ne (hne20 k) (hne21 k)
        have hcons_fst : ∀ (a : g × V) (t : Fin p' → g × V),
            (fun k ↦ (Fin.cons (α := fun _ ↦ g × V) a t k).1) =
              Fin.cons a.1 (fun k ↦ (t k).1) := fun a t ↦ by
          ext k; refine Fin.cases rfl (fun _ ↦ rfl) k
        simp only [P, zL, Prod.smul_snd, Units.smul_def, insPairLT_sign, hsign_gt,
          liftRepBilin_apply, liftCochainToV_apply, hc0, hc1, hna, Equiv.Perm.mul_apply,
          Equiv.swap_apply_left, Equiv.swap_apply_right, hswap_tail, Function.comp_apply,
          h0_lt, h1_lt, htail_lt, hcons_fst, LinearMap.commBracket_apply, removeTwoIdx_apply,
          map_zero, add_zero]
        have hcons_sub :
            g_c.apply (Fin.cons (mul (ys i) (ys j) - mul (ys j) (ys i))
              (removeTwo ys i j hij)) z =
              g_c.apply (Fin.cons (mul (ys i) (ys j)) (removeTwo ys i j hij)) z -
                g_c.apply (Fin.cons (mul (ys j) (ys i)) (removeTwo ys i j hij)) z := by
          rw [sub_eq_add_neg, g_c.apply_cons_add, ← neg_one_smul R, g_c.apply_cons_smul,
            neg_one_smul, ← sub_eq_add_neg]
        change -((-((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) •
            g_c.apply (Fin.cons (mul (ys i) (ys j)) (removeTwo ys i j hij)) z) +
          (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) •
            g_c.apply (Fin.cons (mul (ys j) (ys i)) (removeTwo ys i j hij)) z) = _
        rw [neg_zsmul, neg_add, neg_neg, ← sub_eq_add_neg, ← smul_sub, ← hcons_sub]
      · simp [hij]
  rw [sub_add_eq_sub_sub]
  have hterm3' := hterm3 p f xs
  rw [hterm1, hterm2]
  change _ + _ - ((PreLie.mnCircle1 (liftCochainToV f) P).apply xsL zL).2 -
      (-1 : ℤ) ^ p • ((PreLie.mnCircle2 F P).apply xsL zL).2 = _
  rw [sub_eq_add_neg _ (((PreLie.mnCircle1 (liftCochainToV f) P).apply xsL zL).2),
    hterm3', hterm4]; abel

/-- Evaluation of `preLieRepCoboundary mul ρ μ 0` on a degree-`0` cochain `ofLinearMap φ`. -/
theorem preLieRepCoboundary_zero_apply (mul : g →ₗ[R] g →ₗ[R] g) (ρ μ : g →ₗ[R] Module.End R V)
    (φ : g →ₗ[R] V) (x y : g) :
    (preLieRepCoboundary mul ρ μ 0 (PreLie.PreLieCochain.ofLinearMap φ)).apply ![x] y =
      ρ x (φ y) + μ y (φ x) - φ (mul x y) := by
  rw [preLieRepCoboundary_apply]; simp

/-- Evaluation of `preLieRepCoboundary mul ρ μ 1` on a degree-`1` cochain `ofBilin θ`. -/
theorem preLieRepCoboundary_one_apply (mul : g →ₗ[R] g →ₗ[R] g) (ρ μ : g →ₗ[R] Module.End R V)
    (θ : g →ₗ[R] g →ₗ[R] V) (x y z : g) :
    (preLieRepCoboundary mul ρ μ 1 (PreLie.PreLieCochain.ofBilin θ)).apply ![x, y] z =
      -(θ (mul x y) z + μ z (θ x y) - θ x (mul y z) - ρ x (θ y z) -
        θ (mul y x) z - μ z (θ y x) + θ y (mul x z) + ρ y (θ x z)) := by
  rw [preLieRepCoboundary_apply]
  dsimp only
  have hs1 : (1 : Fin 2).succAbove (0 : Fin 1) = 0 := by decide
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero, zero_add,
    Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul, Fin.succAbove_zero,
    hs1, PreLie.PreLieCochain.ofBilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.cons_zero, lt_self_iff_false, Fin.zero_lt_one, Fin.not_lt_zero, ↓reduceDIte,
    LinearMap.commBracket_apply, map_sub, LinearMap.sub_apply]
  abel

end CoboundaryAndCohomology

end Papers.arxiv_2302_07178
