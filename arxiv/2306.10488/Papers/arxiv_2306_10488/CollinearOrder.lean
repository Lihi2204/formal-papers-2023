module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiu-Yuen Cheng, Zhongzi Wang,
   "Distributions of points on non-extensible closed curves in $\R^3$ realizing maximum
   energies", arXiv:2306.10488, https://arxiv.org/abs/2306.10488, DOI:
   https://doi.org/10.1007/s10711-023-00808-9. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.10488/README.md.
-/

public import Papers.arxiv_2306_10488.Coplanarity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Collinear Boundary Ordering and Planar Rotation Tools

Formalization of non-constancy of planar maximizers, planar `rotVec` angle-rotation tools, sorted
bijection and discrete intermediate-value helpers, and the degenerate collinear boundary reordering
of Proposition `\label{convex2}` Part (iii) from Shiu-Yuen Cheng and Zhongzi Wang, *Distributions of
points on non-extensible closed curves in $\mathbb{R}^3$ realizing maximum energies*
(`arXiv:2306.10488`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.10488».exists_ne_of_isMax`: every `2 ≤ n` maximizer has two distinct
  vertices.
* `Papers.«arxiv-2306.10488».rotVec`: planar rotation operator and squared-distance change identity
  (`norm_sub_rotVec_sq_sub`).
* `Papers.«arxiv-2306.10488».exists_sorted_emb_of_finset`,
  `Papers.«arxiv-2306.10488».exists_step_crossing_asc`,
  `Papers.«arxiv-2306.10488».exists_step_crossing_desc`: sorting and discrete IVT helpers.
* `Papers.«arxiv-2306.10488».collinear_boundary_order_unitBounded`: degenerate collinear branch of
  Proposition 3.2(iii).

## Source correspondence

* Section 3 (`Cheng-Wang_4.tex`, lines 420–425, 494, 503–530): Conventions `(*)` and boundary
  reordering `\Gamma_n` in the degenerate collinear case.

-/

public section

open Filter Module Set
open scoped BigOperators Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2306_10488

/-! ### Section 1: Non-Constancy, Planar Rotation, Sorting, and Discrete IVT -/

section Helpers

/-- Every maximizer of `pairEnergyWithBot f` over `IsUnitBoundedEdges` polygons in `ℝ²` (`2 ≤ n`,
`StrictMonoOn f (Set.Ioi 0)`) has at least two distinct vertices. -/
theorem exists_ne_of_isMax {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Ioi 0))
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hmax : ∀ r : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f q) :
    ∃ i j : Fin n, q i ≠ q j := by
  by_contra hall
  push Not at hall
  let u : Polygon (EuclideanSpace ℝ (Fin 2)) n := Polygon.unitRegular n 0 0
  have hu_edge : IsUnitBoundedEdges u :=
    isUnitBoundedEdges_iff.mpr fun i ↦ (Polygon.edgeLength_unitRegular hn 0 0 i).le
  have hne_bot : pairEnergyWithBot f q ≠ ⊥ := pairEnergyWithBot_ne_bot_of_isMax le_rfl hn hmax
  have hu_pos : ∀ a b : Fin n, a < b → 0 < dist (u a) (u b) := fun a b hab ↦ by
    have h1 := one_le_dist_unitRegularSpace hn hab.ne
    rw [unitRegularSpace_apply, unitRegularSpace_apply, isometry_stdEmbed23.dist_eq] at h1
    change 1 ≤ dist (u a) (u b) at h1
    linarith
  have hlt : pairEnergyWithBot f q < pairEnergyWithBot f u :=
    pairEnergyWithBot_lt_of_dist_le_and_lt hf hne_bot
      (fun a b hab ↦ by rw [hall a b, dist_self]; exact (hu_pos a b hab).le)
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.mk_lt_mk.mpr zero_lt_one, by
        rw [hall ⟨0, by omega⟩ ⟨1, by omega⟩, dist_self]
        exact hu_pos ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr zero_lt_one)⟩
  exact (hmax u hu_edge).not_gt hlt

/-- Counterclockwise rotation by angle `θ` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rotVec (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Real.cos θ • v + Real.sin θ • rot90 v

/-- Definitional unfolding of `rotVec`. -/
theorem rotVec_def (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rotVec θ v = Real.cos θ • v + Real.sin θ • rot90 v := by rfl

/-- `rotVec θ` preserves Euclidean norm. -/
theorem rotVec_norm (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ‖rotVec θ v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [rotVec_def, norm_add_sq_real, norm_smul, norm_smul, rot90_norm, Real.norm_eq_abs,
    Real.norm_eq_abs, inner_smul_left, inner_smul_right, inner_rot90,
    EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self, starRingEnd_apply, star_trivial,
    mul_zero, mul_zero, mul_zero, add_zero, mul_pow, mul_pow, sq_abs, sq_abs]
  have hid : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  linear_combination (‖v‖ ^ 2) * hid

/-- Rotating a subset around pivot `O` by `θ` is an isometry. -/
theorem isometry_rotateAround (O : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Isometry (fun x : EuclideanSpace ℝ (Fin 2) ↦ O + rotVec θ (x - O)) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : (O + rotVec θ (x - O)) - (O + rotVec θ (y - O)) = rotVec θ (x - y) := by
    simp only [rotVec_def, rot90_def, add_sub_add_left_eq_sub]
    ext j; fin_cases j <;> simp [EuclideanSpace.basisFun_apply] <;> ring
  rw [hsub, rotVec_norm]

/-- Norm of displacement `rotVec θ v - v` is `2 * |sin (θ / 2)| * ‖v‖`. -/
theorem norm_rotVec_sub (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖rotVec θ v - v‖ ≤ |θ| * ‖v‖ := by
  have hsq : ‖rotVec θ v - v‖ ^ 2 = (2 * Real.sin (θ / 2) * ‖v‖) ^ 2 := by
    have hin : ⟪rotVec θ v, v⟫ = Real.cos θ * ‖v‖ ^ 2 := by
      have h0 : ⟪rot90 v, v⟫ = 0 := by
        rw [real_inner_comm, inner_rot90, EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self]
      rw [rotVec_def, inner_add_left, inner_smul_left, inner_smul_left, starRingEnd_apply,
        star_trivial, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, h0,
        mul_zero, add_zero]
    rw [norm_sub_sq_real, rotVec_norm, hin]
    have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      have hid := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      linarith
    linear_combination (2 * ‖v‖ ^ 2) * hcos
  have hnorm : ‖rotVec θ v - v‖ = 2 * |Real.sin (θ / 2)| * ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [hsq]; simp only [mul_pow, sq_abs]
  rw [hnorm]
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have habs : 2 * |Real.sin (θ / 2)| ≤ |θ| := by
    rw [abs_div, abs_two] at hsin
    linarith
  exact mul_le_mul_of_nonneg_right habs (norm_nonneg v)

/-- Exact squared-distance change when `v` is rotated around the origin by `θ` while `u` is fixed:
`‖u - rotVec θ v‖ ^ 2 - ‖u - v‖ ^ 2` equals
`4 * sin (θ / 2) * (sin (θ / 2) * ⟪u, v⟫ + cos (θ / 2) * areaForm u v)`. -/
theorem norm_sub_rotVec_sq_sub (θ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖u - rotVec θ v‖ ^ 2 - ‖u - v‖ ^ 2 =
      4 * Real.sin (θ / 2) *
        (Real.sin (θ / 2) * ⟪u, v⟫ +
          Real.cos (θ / 2) * EuclideanGeometry.stdPlaneOrientation.areaForm u v) := by
  have hin : ⟪u, rotVec θ v⟫ =
      Real.cos θ * ⟪u, v⟫ - Real.sin θ * EuclideanGeometry.stdPlaneOrientation.areaForm u v := by
    rw [rotVec_def, inner_add_right, inner_smul_right, inner_smul_right, inner_rot90,
      EuclideanGeometry.stdPlaneOrientation.areaForm_swap v u]
    ring
  rw [norm_sub_sq_real, norm_sub_sq_real, rotVec_norm, hin]
  have h1 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    have hid := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith
  have h2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    exact this
  linear_combination (2 * ⟪u, v⟫) * h1 +
    (2 * EuclideanGeometry.stdPlaneOrientation.areaForm u v) * h2

/-- Sorting embedding of any subset `I : Finset (Fin n)` along a real-valued key `val : Fin n → ℝ`,
breaking ties deterministically by index. -/
theorem exists_sorted_emb_of_finset {n : ℕ} (I : Finset (Fin n)) (val : Fin n → ℝ) :
    ∃ e : Fin I.card ↪ Fin n,
      Set.range e = (I : Set (Fin n)) ∧
      ∀ p q : Fin I.card, p ≤ q → val (e p) ≤ val (e q) := by
  classical
  let key : Fin n → ℝ ×ₗ ℕ := fun i ↦ toLex (val i, i.val)
  have hkey_inj : Function.Injective key := fun i j h ↦ by
    have h2 : i.val = j.val := congrArg (fun z : ℝ ×ₗ ℕ ↦ (ofLex z).2) h
    exact Fin.ext h2
  let S : Finset (ℝ ×ₗ ℕ) := I.image key
  have hS_card : S.card = I.card := Finset.card_image_of_injOn (fun a _ b _ h ↦ hkey_inj h)
  let emb : Fin I.card ↪o ℝ ×ₗ ℕ := S.orderEmbOfFin hS_card
  have hex : ∀ p : Fin I.card, ∃ i ∈ I, key i = emb p := fun p ↦
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hS_card p)
  let f : Fin I.card → Fin n := fun p ↦ (hex p).choose
  have hf_mem : ∀ p : Fin I.card, f p ∈ I := fun p ↦ (hex p).choose_spec.1
  have hf_key : ∀ p : Fin I.card, key (f p) = emb p := fun p ↦ (hex p).choose_spec.2
  have hf_inj : Function.Injective f := fun p q h ↦
    emb.injective (by rw [← hf_key p, ← hf_key q, h])
  refine ⟨⟨f, hf_inj⟩, ?_, ?_⟩
  · ext i; constructor
    · rintro ⟨p, rfl⟩; exact Finset.mem_coe.mpr (hf_mem p)
    · intro hi
      obtain ⟨p, hp⟩ : key i ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem key (Finset.mem_coe.mp hi))
      exact ⟨p, hkey_inj ((hf_key p).trans hp)⟩
  · intro p q hpq
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact le_rfl
    · have hlt_key : key (f p) < key (f q) := by
        rw [hf_key p, hf_key q]; exact emb.strictMono hlt
      rcases Prod.Lex.lt_iff.mp hlt_key with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact h1.le

/-- Variant of `exists_sorted_emb_of_finset` indexed by an explicit cardinality `k = I.card`. -/
theorem exists_sorted_emb_of_finset_card {n k : ℕ} (I : Finset (Fin n)) (hk : I.card = k)
    (val : Fin n → ℝ) :
    ∃ e : Fin k ↪ Fin n,
      Set.range e = (I : Set (Fin n)) ∧
      ∀ p q : Fin k, p ≤ q → val (e p) ≤ val (e q) := by
  obtain ⟨e, hrng, hord⟩ := exists_sorted_emb_of_finset I val
  refine ⟨(finCongr hk.symm).toEmbedding.trans e, ?_, ?_⟩
  · rw [← hrng]; ext x; constructor
    · rintro ⟨p, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨p, rfl⟩; exact ⟨finCongr hk p, by simp⟩
  · intro p q hpq; exact hord _ _ (Fin.mk_le_mk.mpr hpq)

/-- Discrete intermediate-value step (ascending): if `g 0 ≤ A < B ≤ g D` and no value `g s`
(`s ≤ D`) falls strictly in `(A, B)`, then some step jumps across `(A, B)`. -/
theorem exists_step_crossing_asc (g : ℕ → ℝ) (D : ℕ) {A B : ℝ} (hAB : A < B)
    (h0 : g 0 ≤ A) (hD : B ≤ g D) (hgap : ∀ s ≤ D, g s ≤ A ∨ B ≤ g s) :
    ∃ s < D, g s ≤ A ∧ B ≤ g (s + 1) := by
  induction D with
  | zero => linarith
  | succ D ih =>
    rcases hgap D (Nat.le_succ D) with hDA | hDB
    · exact ⟨D, Nat.lt_succ_self D, hDA, hD⟩
    · obtain ⟨s, hs, h1, h2⟩ := ih hDB (fun t ht ↦ hgap t (Nat.le_succ_of_le ht))
      exact ⟨s, Nat.lt_succ_of_lt hs, h1, h2⟩

/-- Discrete intermediate-value step (descending): if `g D ≤ A < B ≤ g 0` and no value `g s`
(`s ≤ D`) falls strictly in `(A, B)`, then some step drops across `(A, B)`. -/
theorem exists_step_crossing_desc (g : ℕ → ℝ) (D : ℕ) {A B : ℝ} (hAB : A < B)
    (h0 : B ≤ g 0) (hD : g D ≤ A) (hgap : ∀ s ≤ D, g s ≤ A ∨ B ≤ g s) :
    ∃ s < D, B ≤ g s ∧ g (s + 1) ≤ A := by
  obtain ⟨s, hs, h1, h2⟩ := exists_step_crossing_asc (fun k ↦ -g k) D (neg_lt_neg hAB)
    (neg_le_neg h0) (neg_le_neg hD) (fun k hk ↦ by
      rcases hgap k hk with h | h
      · exact Or.inr (neg_le_neg h)
      · exact Or.inl (neg_le_neg h))
  exact ⟨s, hs, neg_le_neg_iff.mp h1, neg_le_neg_iff.mp h2⟩

end Helpers

/-! ### Section 2: Collinear Case of Proposition 3.2(iii)–(iv) -/

section CollinearCase

/-- In the degenerate collinear case (`¬ (interior (q.hull ℝ)).Nonempty`), any maximizer `q`
(`2 ≤ n`, `StrictMonoOn f (Set.Ioi 0)`) admits a vertex permutation `Γ_n = ⟨q ∘ σ⟩` satisfying
`IsCollinearConvex Γ_n` and `IsUnitBoundedEdges Γ_n`. -/
theorem collinear_boundary_order_unitBounded {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Ioi 0))
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hq : IsUnitBoundedEdges q)
    (hmax : ∀ r : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f q)
    (hnot : ¬ (interior (q.hull ℝ)).Nonempty) :
    ∃ σ : Fin n ≃ Fin n,
      IsCollinearConvex (⟨q ∘ σ⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) n) ∧
      IsUnitBoundedEdges (⟨q ∘ σ⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) n) := by
  obtain ⟨i_ne₁, i_ne₂, hne⟩ := exists_ne_of_isMax hn hf hmax
  have hdim_ne2 : Module.finrank ℝ (vectorSpan ℝ (Set.range q)) ≠ 2 := fun h ↦ hnot (by
    rw [Polygon.hull_def, Polygon.vertexSet_def]
    exact nonempty_interior_convexHull_of_finrank_two _ h)
  have hdim_le2 : Module.finrank ℝ (vectorSpan ℝ (Set.range q)) ≤ 2 := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (vectorSpan ℝ (Set.range q))
  have hv_ne : q i_ne₁ - q i_ne₂ ≠ 0 := sub_ne_zero.mpr hne
  have hv_mem : q i_ne₁ - q i_ne₂ ∈ vectorSpan ℝ (Set.range q) :=
    vsub_mem_vectorSpan ℝ ⟨i_ne₁, rfl⟩ ⟨i_ne₂, rfl⟩
  have hdim_pos : 0 < Module.finrank ℝ (vectorSpan ℝ (Set.range q)) := by
    have : Nontrivial (vectorSpan ℝ (Set.range q)) :=
      ⟨⟨⟨q i_ne₁ - q i_ne₂, hv_mem⟩, 0, fun h ↦ hv_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have hdim1 : Module.finrank ℝ (vectorSpan ℝ (Set.range q)) = 1 := by omega
  let v₀ := q i_ne₁ - q i_ne₂
  let u := ‖v₀‖⁻¹ • v₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv_ne)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  have hu_mem : u ∈ vectorSpan ℝ (Set.range q) := Submodule.smul_mem _ _ hv_mem
  have hu_ne : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu_norm; norm_num at hu_norm
  have hspan_eq : ℝ ∙ u = vectorSpan ℝ (Set.range q) := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
    (by rw [finrank_span_singleton hu_ne, hdim1])
  let a₀ : Fin n := ⟨0, by omega⟩
  let c : EuclideanSpace ℝ (Fin 2) := q a₀
  let x : Fin n → ℝ := fun i ↦ ⟪q i - c, u⟫
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have hline : ∀ i : Fin n, q i = c + x i • u := fun i ↦ by
    have hmem : q i - c ∈ ℝ ∙ u := hspan_eq ▸ vsub_mem_vectorSpan ℝ ⟨i, rfl⟩ ⟨a₀, rfl⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    have hxr : x i = r := by
      dsimp only [x]; rw [← hr, inner_smul_left, starRingEnd_apply, star_trivial, huu, mul_one]
    rw [hxr, hr, add_sub_cancel]
  have hx_dist : ∀ i j : Fin n, dist (q i) (q j) = |x i - x j| := fun i j ↦ by
    rw [hline i, hline j, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      hu_norm, mul_one, Real.norm_eq_abs]
  obtain ⟨a, _, ha_min⟩ := Finset.exists_min_image Finset.univ x ⟨a₀, Finset.mem_univ _⟩
  obtain ⟨b, _, hb_max⟩ := Finset.exists_max_image Finset.univ x ⟨a₀, Finset.mem_univ _⟩
  have hxa_lt_xb : x a < x b := by
    refine lt_of_le_of_ne (ha_min b (Finset.mem_univ _)) fun heq ↦ hne ?_
    have h1 : x i_ne₁ = x a := le_antisymm
      ((hb_max i_ne₁ (Finset.mem_univ _)).trans heq.symm.le) (ha_min i_ne₁ (Finset.mem_univ _))
    have h2 : x i_ne₂ = x a := le_antisymm
      ((hb_max i_ne₂ (Finset.mem_univ _)).trans heq.symm.le) (ha_min i_ne₂ (Finset.mem_univ _))
    rw [hline i_ne₁, hline i_ne₂, h1, h2]
  obtain ⟨L, hLn, hrot_L, hL0⟩ := exists_finRotate_offset a b
  have hL_pos : 1 ≤ L := Nat.pos_of_ne_zero fun h ↦ by
    rw [hL0.mp h] at hxa_lt_xb; exact lt_irrefl _ hxa_lt_xb
  let arcIdx : ℕ → Fin n := fun s ↦ (finRotate n)^[s] a
  have harc_inj : ∀ s₁ s₂ : ℕ, s₁ < n → s₂ < n → arcIdx s₁ = arcIdx s₂ → s₁ = s₂ :=
    fun s₁ s₂ h1 h2 heq ↦ by
      have hv := congrArg Fin.val heq
      simp only [arcIdx, finRotate_iterate_val_eq_mod] at hv
      have hmod1 : (a.val + s₁) % n = if a.val + s₁ < n then a.val + s₁ else a.val + s₁ - n := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hmod2 : (a.val + s₂) % n = if a.val + s₂ < n then a.val + s₂ else a.val + s₂ - n := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod1, hmod2] at hv; split_ifs at hv <;> omega
  let I₁ : Finset (Fin n) := (Finset.range (L + 1)).image arcIdx
  have hI₁_card : I₁.card = L + 1 := (Finset.card_image_of_injOn fun s₁ hs₁ s₂ hs₂ ↦
    harc_inj s₁ s₂ (by simp only [Finset.mem_coe, Finset.mem_range] at hs₁; omega)
      (by simp only [Finset.mem_coe, Finset.mem_range] at hs₂; omega)).trans (Finset.card_range _)
  let I₂ : Finset (Fin n) := Finset.univ \ I₁
  have hI₂_card : I₂.card = n - (L + 1) := by
    have hdisj : Disjoint I₁ I₂ := disjoint_sdiff_self_right
    have hunion : I₁ ∪ I₂ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I₁)
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hI₁_card] at hsum
    omega
  obtain ⟨e₁, he₁_rng, he₁_ord⟩ := exists_sorted_emb_of_finset_card I₁ hI₁_card x
  obtain ⟨e₂, he₂_rng, he₂_ord⟩ := exists_sorted_emb_of_finset_card I₂ hI₂_card (fun i ↦ -x i)
  have he₂_desc : ∀ p q : Fin (n - (L + 1)), p ≤ q → x (e₂ q) ≤ x (e₂ p) := fun p q hpq ↦
    neg_le_neg_iff.mp (he₂_ord p q hpq)
  obtain ⟨σ, hσ_lt, hσ_ge⟩ : ∃ σ : Fin n ≃ Fin n,
      (∀ s : ℕ, (hs : s < L + 1) → σ ⟨s, by omega⟩ = e₁ ⟨s, hs⟩) ∧
      (∀ s : ℕ, (hs1 : L + 1 ≤ s) → (hs : s < n) → σ ⟨s, hs⟩ = e₂ ⟨s - (L + 1), by omega⟩) := by
    let σ_fun : Fin n → Fin n := fun p ↦
      if hp : p.val < L + 1 then e₁ ⟨p.val, hp⟩
      else e₂ ⟨p.val - (L + 1), by omega⟩
    have hσ_inj : Function.Injective σ_fun := fun p q heq ↦ by
      dsimp only [σ_fun] at heq
      split_ifs at heq
      · have := congrArg Fin.val (e₁.injective heq); ext; simpa using this
      · exfalso
        have h1 : e₁ ⟨p.val, by omega⟩ ∈ (I₁ : Set (Fin n)) := he₁_rng ▸ Set.mem_range_self _
        have h2 : e₂ ⟨q.val - (L + 1), by omega⟩ ∈ (I₂ : Set (Fin n)) :=
          he₂_rng ▸ Set.mem_range_self _
        rw [← heq] at h2
        exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp h2)).2 (Finset.mem_coe.mp h1)
      · exfalso
        have h1 : e₂ ⟨p.val - (L + 1), by omega⟩ ∈ (I₂ : Set (Fin n)) :=
          he₂_rng ▸ Set.mem_range_self _
        have h2 : e₁ ⟨q.val, by omega⟩ ∈ (I₁ : Set (Fin n)) := he₁_rng ▸ Set.mem_range_self _
        rw [heq] at h1
        exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp h1)).2 (Finset.mem_coe.mp h2)
      · have := congrArg Fin.val (e₂.injective heq); dsimp at this; ext; omega
    let σ₀ : Fin n ≃ Fin n :=
      Equiv.ofBijective σ_fun ((Fintype.bijective_iff_injective_and_card σ_fun).mpr ⟨hσ_inj, rfl⟩)
    refine ⟨σ₀, fun s hs ↦ ?_, fun s hs1 hs2 ↦ ?_⟩
    · change σ_fun ⟨s, by omega⟩ = _; dsimp only [σ_fun]; simp [hs]
    · change σ_fun ⟨s, hs2⟩ = _; dsimp only [σ_fun]; simp [show ¬ s < L + 1 by omega]
  let Γ : Polygon (EuclideanSpace ℝ (Fin 2)) n := ⟨q ∘ σ⟩
  have hxΓ : ∀ p : Fin n, ⟪Γ p - c, u⟫ = x (σ p) := fun _ ↦ rfl
  have hx0_min : x (σ ⟨0, by omega⟩) = x a := by
    have ha_in : a ∈ (I₁ : Set (Fin n)) := Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
    obtain ⟨p₀, hp₀⟩ := he₁_rng ▸ ha_in
    have hle := he₁_ord ⟨0, by omega⟩ p₀ (Fin.mk_le_mk.mpr (Nat.zero_le _))
    rw [← hσ_lt 0 (by omega), hp₀] at hle
    exact le_antisymm hle (ha_min _ (Finset.mem_univ _))
  have hxL_max : x (σ ⟨L, hLn⟩) = x b := by
    have hb_in : b ∈ (I₁ : Set (Fin n)) := Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨L, Finset.mem_range.mpr (by omega), hrot_L⟩)
    obtain ⟨pL, hpL⟩ := he₁_rng ▸ hb_in
    have hge := he₁_ord pL ⟨L, by omega⟩ (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ pL.isLt))
    rw [← hσ_lt L (by omega), hpL] at hge
    exact le_antisymm (hb_max _ (Finset.mem_univ _)) hge
  have hcol : IsCollinearConvex Γ := by
    rw [isCollinearConvex_iff]
    refine ⟨c, u, ⟨0, by omega⟩, L, hu_norm, hLn, fun k ↦ ⟨x (σ k), hline (σ k)⟩, ?_, ?_⟩
    · intro s₁ s₂ hs₁₂ hs₂L
      have h1 : (finRotate n)^[s₁] ⟨0, by omega⟩ = ⟨s₁, by omega⟩ := by
        ext; rw [finRotate_iterate_val_eq_mod, zero_add, Nat.mod_eq_of_lt (by omega)]
      have h2 : (finRotate n)^[s₂] ⟨0, by omega⟩ = ⟨s₂, by omega⟩ := by
        ext; rw [finRotate_iterate_val_eq_mod, zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2, hxΓ, hxΓ, hσ_lt s₁ (by omega), hσ_lt s₂ (by omega)]
      exact he₁_ord ⟨s₁, by omega⟩ ⟨s₂, by omega⟩ (Fin.mk_le_mk.mpr hs₁₂)
    · intro s₁ s₂ hLs₁ hs₁₂ hs₂n
      have hval : ∀ s : ℕ, L ≤ s → s ≤ n → x (σ ((finRotate n)^[s] ⟨0, by omega⟩)) =
          if hs_lt : s < n then x (σ ⟨s, hs_lt⟩) else x a := fun s hs1 hs2 ↦ by
        split_ifs with hs_lt
        · have hrot : (finRotate n)^[s] ⟨0, by omega⟩ = ⟨s, hs_lt⟩ := by
            ext; rw [finRotate_iterate_val_eq_mod, zero_add, Nat.mod_eq_of_lt hs_lt]
          rw [hrot]
        · have hsn : s = n := by omega
          have hrot : (finRotate n)^[n] ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
            ext; rw [finRotate_iterate_val_eq_mod, zero_add, Nat.mod_self]
          rw [hsn, hrot, hx0_min]
      rw [hxΓ, hxΓ, hval s₂ (hLs₁.trans hs₁₂) hs₂n, hval s₁ hLs₁ (hs₁₂.trans hs₂n)]
      split_ifs with h2_lt h1_lt
      · rcases eq_or_lt_of_le hLs₁ with heqL | hs₁_gt
        · rw [show (⟨s₁, h1_lt⟩ : Fin n) = ⟨L, hLn⟩ from Fin.ext heqL.symm, hxL_max]
          exact hb_max _ (Finset.mem_univ _)
        · have hs₂_gt : L + 1 ≤ s₂ := by omega
          rw [hσ_ge s₂ hs₂_gt h2_lt, hσ_ge s₁ hs₁_gt h1_lt]
          exact he₂_desc ⟨s₁ - (L + 1), by omega⟩ ⟨s₂ - (L + 1), by omega⟩
            (Fin.mk_le_mk.mpr (by omega))
      · omega
      · exact ha_min _ (Finset.mem_univ _)
      · exact le_rfl
  have hstep_q : ∀ s : ℕ, |x (arcIdx (s + 1)) - x (arcIdx s)| ≤ 1 := fun s ↦ by
    rw [abs_sub_comm, ← hx_dist]
    simpa [arcIdx, Function.iterate_succ_apply', Polygon.edgeLength_def] using
      isUnitBoundedEdges_iff.mp hq (arcIdx s)
  have hunit : IsUnitBoundedEdges Γ := by
    rw [isUnitBoundedEdges_iff]
    intro r
    rw [Polygon.edgeLength_def, show dist (Γ r) (Γ (finRotate n r)) =
      |x (σ r) - x (σ (finRotate n r))| from hx_dist (σ r) (σ (finRotate n r))]
    rcases lt_or_ge r.val L with hltL | hgeL
    · have hrot : finRotate n r = ⟨r.val + 1, by omega⟩ :=
        Fin.ext (Fin.coe_finRotate_of_add_one_lt (by omega))
      rw [hrot, hσ_lt r.val (by omega), hσ_lt (r.val + 1) (by omega)]
      set A := x (e₁ ⟨r.val, by omega⟩)
      set B := x (e₁ ⟨r.val + 1, by omega⟩)
      have hAB_le : A ≤ B := he₁_ord ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩
        (Fin.mk_le_mk.mpr (Nat.le_succ _))
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hAB_le)]
      rcases eq_or_lt_of_le hAB_le with heq | hAB
      · linarith
      · have h0 : x (arcIdx 0) ≤ A := ha_min _ (Finset.mem_univ _)
        have hD : B ≤ x (arcIdx L) := by
          rw [show arcIdx L = b from hrot_L, ← hxL_max, hσ_lt L (by omega)]
          exact he₁_ord ⟨r.val + 1, by omega⟩ ⟨L, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
        have hgap : ∀ s ≤ L, x (arcIdx s) ≤ A ∨ B ≤ x (arcIdx s) := fun s hs ↦ by
          have hs_in : arcIdx s ∈ (I₁ : Set (Fin n)) := Finset.mem_coe.mpr
            (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (by omega), rfl⟩)
          obtain ⟨p, hp⟩ := he₁_rng ▸ hs_in
          rw [← hp]
          rcases le_or_gt p.val r.val with hpr | hpr
          · exact Or.inl (he₁_ord p ⟨r.val, by omega⟩ (Fin.mk_le_mk.mpr hpr))
          · exact Or.inr (he₁_ord ⟨r.val + 1, by omega⟩ p (Fin.mk_le_mk.mpr (by omega)))
        obtain ⟨s, _, hs1, hs2⟩ := exists_step_crossing_asc (fun s ↦ x (arcIdx s)) L hAB h0 hD hgap
        have hstep := hstep_q s
        rw [abs_of_nonneg (by linarith)] at hstep
        linarith
    · set A := x (σ (finRotate n r))
      set B := x (σ r)
      have hAB_le : A ≤ B := by
        rcases eq_or_lt_of_le (show r.val + 1 ≤ n from r.isLt) with hlast | hlt
        · have hrot : finRotate n r = ⟨0, by omega⟩ :=
            Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; simp [hlast])
          dsimp only [A, B]; rw [hrot, hx0_min]
          exact ha_min _ (Finset.mem_univ _)
        · have hrot : finRotate n r = ⟨r.val + 1, hlt⟩ :=
            Fin.ext (Fin.coe_finRotate_of_add_one_lt hlt)
          dsimp only [A, B]; rw [hrot]
          rcases eq_or_lt_of_le hgeL with heqL | hr_gt
          · exact (hb_max _ (Finset.mem_univ _)).trans_eq
              (by rw [← hxL_max, show (⟨L, hLn⟩ : Fin n) = r from Fin.ext heqL])
          · rw [hσ_ge r.val hr_gt r.isLt, hσ_ge (r.val + 1) (by omega) hlt]
            exact he₂_desc ⟨r.val - (L + 1), by omega⟩ ⟨r.val + 1 - (L + 1), by omega⟩
              (Fin.mk_le_mk.mpr (by omega))
      rw [abs_of_nonneg (sub_nonneg.mpr hAB_le)]
      rcases eq_or_lt_of_le hAB_le with heq | hAB
      · linarith
      · have h0 : B ≤ x (arcIdx L) := by
          rw [show arcIdx L = b from hrot_L]; exact hb_max _ (Finset.mem_univ _)
        have hD : x (arcIdx (L + (n - L))) ≤ A := by
          have hn_eq : L + (n - L) = n := by omega
          have hrot : arcIdx n = a := by
            ext; rw [show arcIdx n = (finRotate n)^[n] a from rfl, finRotate_iterate_val_eq_mod,
              Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
          rw [hn_eq, hrot]; exact ha_min _ (Finset.mem_univ _)
        have hgap : ∀ t ≤ n - L, x (arcIdx (L + t)) ≤ A ∨ B ≤ x (arcIdx (L + t)) := fun t ht ↦ by
          rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
          · exact Or.inr (by rw [add_zero]; exact h0)
          rcases eq_or_lt_of_le ht with ht_eq | ht_lt
          · exact Or.inl (by rw [ht_eq]; exact hD)
          · have hs_not : arcIdx (L + t) ∉ I₁ := by
              intro hmem
              obtain ⟨s', hs', heq'⟩ := Finset.mem_image.mp hmem
              rw [Finset.mem_range] at hs'
              have := harc_inj (L + t) s' (by omega) (by omega) heq'.symm
              omega
            have hs_in : arcIdx (L + t) ∈ (I₂ : Set (Fin n)) :=
              Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs_not⟩)
            obtain ⟨p, hp⟩ := he₂_rng ▸ hs_in
            rw [← hp]
            rcases eq_or_lt_of_le hgeL with hrL | hr_gt
            · refine Or.inl ?_
              have hlt1 : L + 1 < n := by omega
              have hrot : finRotate n r = ⟨L + 1, hlt1⟩ :=
                Fin.ext (by rw [Fin.coe_finRotate_of_add_one_lt (by omega), ← hrL])
              have hσL1 : σ ⟨L + 1, hlt1⟩ = e₂ ⟨0, by omega⟩ := by
                rw [hσ_ge (L + 1) le_rfl hlt1]
                congr 1; exact Fin.ext (Nat.sub_self _)
              have hA_eq : A = x (e₂ ⟨0, by omega⟩) := by
                dsimp only [A]; rw [hrot, hσL1]
              rw [hA_eq]
              exact he₂_desc ⟨0, by omega⟩ p (Fin.mk_le_mk.mpr (Nat.zero_le _))
            · have hp_ge : r.val - (L + 1) < n - (L + 1) := by omega
              rcases le_or_gt p.val (r.val - (L + 1)) with hpr | hpr
              · refine Or.inr ?_
                have hB_eq : B = x (e₂ ⟨r.val - (L + 1), hp_ge⟩) := by
                  dsimp only [B]; rw [hσ_ge r.val hr_gt r.isLt]
                rw [hB_eq]
                exact he₂_desc p ⟨r.val - (L + 1), hp_ge⟩ (Fin.mk_le_mk.mpr hpr)
              · refine Or.inl ?_
                have hlt1 : r.val + 1 < n := by omega
                have hrot : finRotate n r = ⟨r.val + 1, hlt1⟩ :=
                  Fin.ext (Fin.coe_finRotate_of_add_one_lt hlt1)
                have hA_eq : A = x (e₂ ⟨r.val + 1 - (L + 1), by omega⟩) := by
                  dsimp only [A]; rw [hrot, hσ_ge (r.val + 1) (by omega) hlt1]
                rw [hA_eq]
                exact he₂_desc ⟨r.val + 1 - (L + 1), by omega⟩ p (Fin.mk_le_mk.mpr (by omega))
        obtain ⟨t, _, ht1, ht2⟩ :=
          exists_step_crossing_desc (fun t ↦ x (arcIdx (L + t))) (n - L) hAB h0 hD hgap
        have hstep := hstep_q (L + t)
        rw [show L + t + 1 = (L + (t + 1)) by omega, abs_of_nonpos (by linarith)] at hstep
        linarith
  exact ⟨σ, hcol, hunit⟩

end CollinearCase

end Papers.arxiv_2306_10488
