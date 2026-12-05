module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Group-Frames for Banach
   Spaces", arXiv:2305.01499 (v1), https://arxiv.org/abs/2305.01499. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# $p$-Left and $p$-Right Regular Representations on $\ell^p(G)$

Formalization of the $p$-left and $p$-right regular representations of a discrete group $G$ on
$\ell^p(G)$, the coordinate-inversion involution $J$, the commutation theorem relating the
commutants and double commutants of the regular representations, and the algebra isomorphism
$A \mapsto J A J$ between their double commutants, proved under standard Lean axioms.

## Main declarations

- `leftRegularEquiv`, `leftRegularRep`, `leftRegularCLM`, `leftRegularRange`:
  the $p$-left regular representation $\lambda : G \to \mathcal{II}(\ell^p(G))$,
  $(\lambda_g a)(u) = a(g^{-1} u)$.
- `rightRegularEquiv`, `rightRegularRep`, `rightRegularCLM`, `rightRegularRange`:
  the $p$-right regular representation $\rho : G \to \mathcal{II}(\ell^p(G))$,
  $(\rho_g a)(u) = a(u g)$.
- `leftRegularCLM_mul_rightRegularCLM`, `leftRegularCLM_comp_rightRegularCLM`:
  pointwise commutation $\lambda_g \rho_h = \rho_h \lambda_g$.
- `invEquiv`, `invCLM`: the isometric linear involution $J$ on $\ell^p(G)$ given by
  $(J a)(g) = a(g^{-1})$, conjugating $\lambda_g$ and $\rho_g$.
- `centralizer_leftRegularRange_eq_doubleCentralizer_rightRegularRange`,
  `centralizer_rightRegularRange_eq_doubleCentralizer_leftRegularRange`:
  for $1 \le p < \infty$, $\lambda(G)' = \rho(G)''$ and $\rho(G)' = \lambda(G)''$.
- `rightDoubleCentralizer`, `leftDoubleCentralizer`, `invConjAlgEquiv`,
  `isUnit_invConjAlgEquiv_iff`, `isometry_invConjAlgEquiv_iff`,
  `isUnit_invConjAlgEquiv_symm_iff`, `isometry_invConjAlgEquiv_symm_iff`:
  the algebra isomorphism $\Phi : \rho(G)'' \xrightarrow{\sim} \lambda(G)''$,
  $\Phi(A) = J A J$, preserving invertibility and isometries in both directions.
- `invConjAlgEquiv_permFin3_witness`: concrete non-vacuity witness on the non-abelian group
  $\mathrm{Perm}(\mathrm{Fin}\ 3)$ over $\mathbb{R}$ with $p = 2$.

## Source correspondence

From `GROUP_BANACH.tex` (arXiv:2305.01499v1):

- Section 2 (`GROUP_BANACH.tex`, lines 169--179): definitions of the $p$-left regular
  representation $\lambda$ and $p$-right regular representation $\rho$.
- Theorem `\label{COMMUTATIONTHEOREM}` (`GROUP_BANACH.tex`, lines 485--511):
  `centralizer_leftRegularRange_eq_doubleCentralizer_rightRegularRange` and
  `centralizer_rightRegularRange_eq_doubleCentralizer_leftRegularRange`.
- Theorem `\label{JAJTHEOREM}` (`GROUP_BANACH.tex`, lines 512--543):
  `invConjAlgEquiv`, `isUnit_invConjAlgEquiv_iff`, `isometry_invConjAlgEquiv_iff`,
  `isUnit_invConjAlgEquiv_symm_iff`, and `isometry_invConjAlgEquiv_symm_iff`.

## Formalization Notes

None.
-/

open scoped ENNReal

namespace Papers.arxiv_2305_01499

public section

private lemma range_comp_equiv {α β : Type*} (e : α ≃ α) (f : α → β) :
    Set.range (fun u ↦ f (e u)) = Set.range f := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨e u, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨e.symm u, by simp⟩

private lemma memℓp_comp_equiv {𝕜 G : Type*} [NontriviallyNormedField 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (e : G ≃ G) (a : lp (fun _ : G ↦ 𝕜) p) :
    Memℓp (fun u ↦ a (e u)) p := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [memℓp_infty_iff, range_comp_equiv e (fun g ↦ ‖a g‖)]
    exact memℓp_infty_iff.mp (lp.memℓp a)
  · have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    rw [memℓp_gen_iff hp]
    exact e.summable_iff.mpr ((memℓp_gen_iff hp).mp (lp.memℓp a))

private def precompLinearIsometryEquiv (𝕜 G : Type*) (p : ℝ≥0∞)
    [NontriviallyNormedField 𝕜] [Fact (1 ≤ p)] (e : G ≃ G) :
    lp (fun _ : G ↦ 𝕜) p ≃ₗᵢ[𝕜] lp (fun _ : G ↦ 𝕜) p where
  toFun a := ⟨fun u ↦ a (e u), memℓp_comp_equiv e a⟩
  invFun a := ⟨fun u ↦ a (e.symm u), memℓp_comp_equiv e.symm a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv a := by ext u; simp
  right_inv a := by ext u; simp
  norm_map' a := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    rcases eq_or_ne p ∞ with rfl | hptop
    · simp only [lp.norm_eq_ciSup, iSup]
      congr 1
      exact range_comp_equiv e (fun g ↦ ‖a g‖)
    · have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
      congr 1
      exact e.tsum_eq (fun g ↦ ‖a g‖ ^ p.toReal)

section LeftRegular

variable (𝕜 G : Type*) (p : ℝ≥0∞) [NontriviallyNormedField 𝕜] [Group G] [Fact (1 ≤ p)]

/-- The $p$-left regular action of `g : G` on `lp (fun _ : G ↦ 𝕜) p` as a linear isometric
equivalence, defined pointwise by `(leftRegularEquiv 𝕜 G p g a) u = a (g⁻¹ * u)`. -/
def leftRegularEquiv (g : G) : lp (fun _ : G ↦ 𝕜) p ≃ₗᵢ[𝕜] lp (fun _ : G ↦ 𝕜) p :=
  precompLinearIsometryEquiv 𝕜 G p (Equiv.mulLeft g⁻¹)

theorem leftRegularEquiv_def (g : G) (a : lp (fun _ : G ↦ 𝕜) p) :
    (leftRegularEquiv 𝕜 G p g a : G → 𝕜) = fun u ↦ a (g⁻¹ * u) := by
  rfl

@[simp, grind =]
theorem leftRegularEquiv_apply (g : G) (a : lp (fun _ : G ↦ 𝕜) p) (u : G) :
    leftRegularEquiv 𝕜 G p g a u = a (g⁻¹ * u) := by
  rfl

@[simp, grind =]
theorem leftRegularEquiv_symm (g : G) :
    (leftRegularEquiv 𝕜 G p g).symm = leftRegularEquiv 𝕜 G p g⁻¹ := by
  ext a u
  change a ((Equiv.mulLeft g⁻¹).symm u) = a ((g⁻¹)⁻¹ * u)
  simp

/-- The $p$-left regular representation of a group `G` on `lp (fun _ : G ↦ 𝕜) p`, as a group
homomorphism `G →* (lp (fun _ : G ↦ 𝕜) p ≃ₗᵢ[𝕜] lp (fun _ : G ↦ 𝕜) p)`. -/
def leftRegularRep : G →* (lp (fun _ : G ↦ 𝕜) p ≃ₗᵢ[𝕜] lp (fun _ : G ↦ 𝕜) p) where
  toFun := leftRegularEquiv 𝕜 G p
  map_one' := by
    ext a u
    simp
  map_mul' g h := by
    ext a u
    simp [mul_assoc]

theorem leftRegularRep_def : ⇑(leftRegularRep 𝕜 G p) = leftRegularEquiv 𝕜 G p := by
  rfl

@[simp, grind =]
theorem leftRegularRep_apply (g : G) (a : lp (fun _ : G ↦ 𝕜) p) (u : G) :
    leftRegularRep 𝕜 G p g a u = a (g⁻¹ * u) := by
  rfl

@[simp, grind =]
theorem leftRegularRep_symm (g : G) :
    (leftRegularRep 𝕜 G p g).symm = leftRegularRep 𝕜 G p g⁻¹ :=
  leftRegularEquiv_symm 𝕜 G p g

@[simp, grind =]
theorem leftRegularRep_single [DecidableEq G] (g h : G) (c : 𝕜) :
    leftRegularRep 𝕜 G p g (lp.single p h c) = lp.single p (g * h) c := by
  ext u
  simp only [leftRegularRep_apply, lp.single_apply, Pi.single_apply]
  congr 1
  exact propext inv_mul_eq_iff_eq_mul

/-- The $p$-left regular operator of `g : G` on `lp (fun _ : G ↦ 𝕜) p`, as a continuous linear
endomorphism. -/
noncomputable def leftRegularCLM (g : G) : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p :=
  (leftRegularRep 𝕜 G p g).toLinearIsometry.toContinuousLinearMap

theorem leftRegularCLM_def (g : G) :
    leftRegularCLM 𝕜 G p g = (leftRegularRep 𝕜 G p g).toLinearIsometry.toContinuousLinearMap := by
  rfl

@[simp, grind =]
theorem leftRegularCLM_apply (g : G) (a : lp (fun _ : G ↦ 𝕜) p) (u : G) :
    leftRegularCLM 𝕜 G p g a u = a (g⁻¹ * u) := by
  rfl

@[simp, grind =]
theorem leftRegularCLM_one : leftRegularCLM 𝕜 G p 1 = 1 := by
  ext a u
  simp

@[simp, grind =]
theorem leftRegularCLM_mul (g h : G) :
    leftRegularCLM 𝕜 G p g * leftRegularCLM 𝕜 G p h = leftRegularCLM 𝕜 G p (g * h) := by
  ext a u
  simp [mul_assoc]

@[simp, grind =]
theorem leftRegularCLM_single [DecidableEq G] (g h : G) (c : 𝕜) :
    leftRegularCLM 𝕜 G p g (lp.single p h c) = lp.single p (g * h) c :=
  leftRegularRep_single 𝕜 G p g h c

/-- The image of `G` under the $p$-left regular representation in the endomorphism algebra of
`lp (fun _ : G ↦ 𝕜) p`. -/
noncomputable def leftRegularRange : Set (lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p) :=
  Set.range (leftRegularCLM 𝕜 G p)

theorem leftRegularRange_def :
    leftRegularRange 𝕜 G p = Set.range (leftRegularCLM 𝕜 G p) := by
  rfl

@[simp, grind =]
theorem mem_leftRegularRange_iff {T : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p} :
    T ∈ leftRegularRange 𝕜 G p ↔ ∃ g : G, leftRegularCLM 𝕜 G p g = T :=
  Iff.rfl

end LeftRegular

section RightRegular

variable (𝕜 G : Type*) (p : ℝ≥0∞) [NontriviallyNormedField 𝕜] [Group G] [Fact (1 ≤ p)]

/-- The $p$-right regular action of `g : G` on `lp (fun _ : G ↦ 𝕜) p` as a linear isometric
equivalence, defined pointwise by `(rightRegularEquiv 𝕜 G p g a) u = a (u * g)`. -/
def rightRegularEquiv (g : G) : lp (fun _ : G ↦ 𝕜) p ≃ₗᵢ[𝕜] lp (fun _ : G ↦ 𝕜) p :=
  precompLinearIsometryEquiv 𝕜 G p (Equiv.mulRight g)

theorem rightRegularEquiv_def (g : G) (a : lp (fun _ : G ↦ 𝕜) p) :
    (rightRegularEquiv 𝕜 G p g a : G → 𝕜) = fun u ↦ a (u * g) := by
  rfl

@[simp, grind =]
theorem rightRegularEquiv_apply (g : G) (a : lp (fun _ : G ↦ 𝕜) p) (u : G) :
    rightRegularEquiv 𝕜 G p g a u = a (u * g) := by
  rfl

@[simp, grind =]
theorem rightRegularEquiv_symm (g : G) :
    (rightRegularEquiv 𝕜 G p g).symm = rightRegularEquiv 𝕜 G p g⁻¹ := by
  ext a u
  change a ((Equiv.mulRight g).symm u) = a (u * g⁻¹)
  simp

/-- The $p$-right regular representation of a group `G` on `lp (fun _ : G ↦ 𝕜) p`, as a group
homomorphism `G →* (lp (fun _ : G ↦ 𝕜) p ≃ₗᵢ[𝕜] lp (fun _ : G ↦ 𝕜) p)`. -/
def rightRegularRep : G →* (lp (fun _ : G ↦ 𝕜) p ≃ₗᵢ[𝕜] lp (fun _ : G ↦ 𝕜) p) where
  toFun := rightRegularEquiv 𝕜 G p
  map_one' := by
    ext a u
    simp
  map_mul' g h := by
    ext a u
    simp [mul_assoc]

theorem rightRegularRep_def : ⇑(rightRegularRep 𝕜 G p) = rightRegularEquiv 𝕜 G p := by
  rfl

@[simp, grind =]
theorem rightRegularRep_apply (g : G) (a : lp (fun _ : G ↦ 𝕜) p) (u : G) :
    rightRegularRep 𝕜 G p g a u = a (u * g) := by
  rfl

@[simp, grind =]
theorem rightRegularRep_symm (g : G) :
    (rightRegularRep 𝕜 G p g).symm = rightRegularRep 𝕜 G p g⁻¹ :=
  rightRegularEquiv_symm 𝕜 G p g

@[simp, grind =]
theorem rightRegularRep_single [DecidableEq G] (g h : G) (c : 𝕜) :
    rightRegularRep 𝕜 G p g (lp.single p h c) = lp.single p (h * g⁻¹) c := by
  ext u
  simp only [rightRegularRep_apply, lp.single_apply, Pi.single_apply]
  congr 1
  exact propext eq_mul_inv_iff_mul_eq.symm

/-- The $p$-right regular operator of `g : G` on `lp (fun _ : G ↦ 𝕜) p`, as a continuous linear
endomorphism. -/
noncomputable def rightRegularCLM (g : G) : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p :=
  (rightRegularRep 𝕜 G p g).toLinearIsometry.toContinuousLinearMap

theorem rightRegularCLM_def (g : G) :
    rightRegularCLM 𝕜 G p g = (rightRegularRep 𝕜 G p g).toLinearIsometry.toContinuousLinearMap := by
  rfl

@[simp, grind =]
theorem rightRegularCLM_apply (g : G) (a : lp (fun _ : G ↦ 𝕜) p) (u : G) :
    rightRegularCLM 𝕜 G p g a u = a (u * g) := by
  rfl

@[simp, grind =]
theorem rightRegularCLM_one : rightRegularCLM 𝕜 G p 1 = 1 := by
  ext a u
  simp

@[simp, grind =]
theorem rightRegularCLM_mul (g h : G) :
    rightRegularCLM 𝕜 G p g * rightRegularCLM 𝕜 G p h = rightRegularCLM 𝕜 G p (g * h) := by
  ext a u
  simp [mul_assoc]

@[simp, grind =]
theorem rightRegularCLM_single [DecidableEq G] (g h : G) (c : 𝕜) :
    rightRegularCLM 𝕜 G p g (lp.single p h c) = lp.single p (h * g⁻¹) c :=
  rightRegularRep_single 𝕜 G p g h c

/-- The image of `G` under the $p$-right regular representation in the endomorphism algebra of
`lp (fun _ : G ↦ 𝕜) p`. -/
noncomputable def rightRegularRange : Set (lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p) :=
  Set.range (rightRegularCLM 𝕜 G p)

theorem rightRegularRange_def :
    rightRegularRange 𝕜 G p = Set.range (rightRegularCLM 𝕜 G p) := by
  rfl

@[simp, grind =]
theorem mem_rightRegularRange_iff {T : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p} :
    T ∈ rightRegularRange 𝕜 G p ↔ ∃ g : G, rightRegularCLM 𝕜 G p g = T :=
  Iff.rfl

/-- Every $p$-left regular operator commutes with every $p$-right regular operator under
multiplication in the endomorphism algebra. -/
theorem leftRegularCLM_mul_rightRegularCLM (g h : G) :
    leftRegularCLM 𝕜 G p g * rightRegularCLM 𝕜 G p h =
      rightRegularCLM 𝕜 G p h * leftRegularCLM 𝕜 G p g := by
  ext a u
  simp [mul_assoc]

/-- Every $p$-left regular operator commutes with every $p$-right regular operator under
composition of continuous linear maps. -/
theorem leftRegularCLM_comp_rightRegularCLM (g h : G) :
    (leftRegularCLM 𝕜 G p g).comp (rightRegularCLM 𝕜 G p h) =
      (rightRegularCLM 𝕜 G p h).comp (leftRegularCLM 𝕜 G p g) :=
  leftRegularCLM_mul_rightRegularCLM 𝕜 G p g h

end RightRegular

section Involution

variable (𝕜 G : Type*) (p : ℝ≥0∞) [NontriviallyNormedField 𝕜] [Group G] [Fact (1 ≤ p)]

/-- The coordinate-inversion isometric linear involution `J` on `lp (fun _ : G ↦ 𝕜) p`, defined
pointwise by `(invEquiv 𝕜 G p a) g = a g⁻¹`. -/
def invEquiv : lp (fun _ : G ↦ 𝕜) p ≃ₗᵢ[𝕜] lp (fun _ : G ↦ 𝕜) p :=
  precompLinearIsometryEquiv 𝕜 G p (Equiv.inv G)

theorem invEquiv_def (a : lp (fun _ : G ↦ 𝕜) p) :
    (invEquiv 𝕜 G p a : G → 𝕜) = fun g ↦ a g⁻¹ := by
  rfl

@[simp, grind =]
theorem invEquiv_apply (a : lp (fun _ : G ↦ 𝕜) p) (g : G) :
    invEquiv 𝕜 G p a g = a g⁻¹ := by
  rfl

@[simp, grind =]
theorem invEquiv_symm : (invEquiv 𝕜 G p).symm = invEquiv 𝕜 G p := by
  ext a g
  rfl

@[simp, grind =]
theorem invEquiv_single [DecidableEq G] (g : G) (c : 𝕜) :
    invEquiv 𝕜 G p (lp.single p g c) = lp.single p g⁻¹ c := by
  ext u
  simp only [invEquiv_apply, lp.single_apply, Pi.single_apply]
  congr 1
  exact propext inv_eq_iff_eq_inv

/-- The coordinate-inversion involution `J` on `lp (fun _ : G ↦ 𝕜) p` as a continuous linear
endomorphism. -/
noncomputable def invCLM : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p :=
  (invEquiv 𝕜 G p).toLinearIsometry.toContinuousLinearMap

theorem invCLM_def : invCLM 𝕜 G p = (invEquiv 𝕜 G p).toLinearIsometry.toContinuousLinearMap := by
  rfl

@[simp, grind =]
theorem invCLM_apply (a : lp (fun _ : G ↦ 𝕜) p) (g : G) :
    invCLM 𝕜 G p a g = a g⁻¹ := by
  rfl

@[simp, grind =]
theorem invCLM_single [DecidableEq G] (g : G) (c : 𝕜) :
    invCLM 𝕜 G p (lp.single p g c) = lp.single p g⁻¹ c :=
  invEquiv_single 𝕜 G p g c

@[simp, grind =]
theorem invCLM_mul_self : invCLM 𝕜 G p * invCLM 𝕜 G p = 1 := by
  ext a g
  simp

@[simp, grind =]
theorem invCLM_comp_invCLM :
    (invCLM 𝕜 G p).comp (invCLM 𝕜 G p) = ContinuousLinearMap.id 𝕜 (lp (fun _ : G ↦ 𝕜) p) :=
  invCLM_mul_self 𝕜 G p

@[simp, grind =]
theorem invCLM_conj_leftRegularCLM (g : G) :
    invCLM 𝕜 G p * leftRegularCLM 𝕜 G p g * invCLM 𝕜 G p = rightRegularCLM 𝕜 G p g := by
  ext a u
  simp

@[simp, grind =]
theorem invCLM_conj_rightRegularCLM (g : G) :
    invCLM 𝕜 G p * rightRegularCLM 𝕜 G p g * invCLM 𝕜 G p = leftRegularCLM 𝕜 G p g := by
  ext a u
  simp

end Involution

section Commutation

variable (𝕜 G : Type*) (p : ℝ≥0∞) [NontriviallyNormedField 𝕜] [Group G] [Fact (1 ≤ p)]

private lemma leftRegularRange_subset_centralizer_rightRegularRange :
    leftRegularRange 𝕜 G p ⊆ Set.centralizer (rightRegularRange 𝕜 G p) := by
  rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
  exact (leftRegularCLM_mul_rightRegularCLM 𝕜 G p g h).symm

private lemma commute_of_mem_centralizer_left_right (hp : p ≠ ⊤)
    {T S : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p}
    (hT : T ∈ Set.centralizer (leftRegularRange 𝕜 G p))
    (hS : S ∈ Set.centralizer (rightRegularRange 𝕜 G p)) :
    S * T = T * S := by
  classical
  have hT_comm : ∀ g : G, leftRegularCLM 𝕜 G p g * T = T * leftRegularCLM 𝕜 G p g := fun g ↦
    hT _ ⟨g, rfl⟩
  have hS_comm : ∀ g : G, rightRegularCLM 𝕜 G p g * S = S * rightRegularCLM 𝕜 G p g := fun g ↦
    hS _ ⟨g, rfl⟩
  have hTS_single : ∀ h : G, T (S (lp.single p h (1 : 𝕜))) = S (T (lp.single p h (1 : 𝕜))) := by
    intro h
    ext w
    have hδ_r : rightRegularCLM 𝕜 G p h⁻¹ (lp.single p (1 : G) (1 : 𝕜)) =
        lp.single p h (1 : 𝕜) := by
      simp
    have hδ_l : leftRegularCLM 𝕜 G p h (lp.single p (1 : G) (1 : 𝕜)) =
        lp.single p h (1 : 𝕜) := by
      simp
    let L₁ : lp (fun _ : G ↦ 𝕜) p →L[𝕜] 𝕜 :=
      (lp.evalCLM 𝕜 (fun _ : G ↦ 𝕜) p w).comp (T.comp (rightRegularCLM 𝕜 G p h⁻¹))
    have hLHS_sum :
        HasSum (fun g : G ↦ L₁ (lp.single p g ((S (lp.single p (1 : G) (1 : 𝕜))) g)))
          (L₁ (S (lp.single p (1 : G) (1 : 𝕜)))) :=
      (lp.hasSum_single hp (S (lp.single p (1 : G) (1 : 𝕜)))).mapL L₁
    have hLHS_val : L₁ (S (lp.single p (1 : G) (1 : 𝕜))) = (T (S (lp.single p h (1 : 𝕜)))) w := by
      change (T (rightRegularCLM 𝕜 G p h⁻¹ (S (lp.single p (1 : G) (1 : 𝕜))))) w = _
      have hcomm := congr_arg (fun f : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p ↦
        f (lp.single p (1 : G) (1 : 𝕜))) (hS_comm h⁻¹)
      change rightRegularCLM 𝕜 G p h⁻¹ (S (lp.single p (1 : G) (1 : 𝕜))) =
        S (rightRegularCLM 𝕜 G p h⁻¹ (lp.single p (1 : G) (1 : 𝕜))) at hcomm
      rw [hcomm, hδ_r]
    have hLHS_term :
        ∀ g : G, L₁ (lp.single p g ((S (lp.single p (1 : G) (1 : 𝕜))) g)) =
          (S (lp.single p (1 : G) (1 : 𝕜))) g *
            (T (lp.single p (1 : G) (1 : 𝕜))) (h⁻¹ * g⁻¹ * w) := by
      intro g
      change (T (rightRegularCLM 𝕜 G p h⁻¹ (lp.single p g
        ((S (lp.single p (1 : G) (1 : 𝕜))) g)))) w = _
      rw [rightRegularCLM_single, inv_inv]
      have h1 : lp.single p (g * h) ((S (lp.single p (1 : G) (1 : 𝕜))) g) =
          (S (lp.single p (1 : G) (1 : 𝕜))) g •
            leftRegularCLM 𝕜 G p (g * h) (lp.single p (1 : G) (1 : 𝕜)) := by
        rw [leftRegularCLM_single, mul_one, ← lp.single_smul, smul_eq_mul, mul_one]
      rw [h1, map_smul]
      have hcomm := congr_arg (fun f : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p ↦
        f (lp.single p (1 : G) (1 : 𝕜))) (hT_comm (g * h))
      change leftRegularCLM 𝕜 G p (g * h) (T (lp.single p (1 : G) (1 : 𝕜))) =
        T (leftRegularCLM 𝕜 G p (g * h) (lp.single p (1 : G) (1 : 𝕜))) at hcomm
      rw [← hcomm]
      simp [mul_assoc]
    have hLHS :
        HasSum (fun g : G ↦
            (S (lp.single p (1 : G) (1 : 𝕜))) g *
              (T (lp.single p (1 : G) (1 : 𝕜))) (h⁻¹ * g⁻¹ * w))
          ((T (S (lp.single p h (1 : 𝕜)))) w) := by
      simpa only [hLHS_val, hLHS_term] using hLHS_sum
    let L₂ : lp (fun _ : G ↦ 𝕜) p →L[𝕜] 𝕜 :=
      (lp.evalCLM 𝕜 (fun _ : G ↦ 𝕜) p w).comp (S.comp (leftRegularCLM 𝕜 G p h))
    have hRHS_sum :
        HasSum (fun u : G ↦ L₂ (lp.single p u ((T (lp.single p (1 : G) (1 : 𝕜))) u)))
          (L₂ (T (lp.single p (1 : G) (1 : 𝕜)))) :=
      (lp.hasSum_single hp (T (lp.single p (1 : G) (1 : 𝕜)))).mapL L₂
    have hRHS_val : L₂ (T (lp.single p (1 : G) (1 : 𝕜))) = (S (T (lp.single p h (1 : 𝕜)))) w := by
      change (S (leftRegularCLM 𝕜 G p h (T (lp.single p (1 : G) (1 : 𝕜))))) w = _
      have hcomm := congr_arg (fun f : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p ↦
        f (lp.single p (1 : G) (1 : 𝕜))) (hT_comm h)
      change leftRegularCLM 𝕜 G p h (T (lp.single p (1 : G) (1 : 𝕜))) =
        T (leftRegularCLM 𝕜 G p h (lp.single p (1 : G) (1 : 𝕜))) at hcomm
      rw [hcomm, hδ_l]
    have hRHS_term :
        ∀ u : G, L₂ (lp.single p u ((T (lp.single p (1 : G) (1 : 𝕜))) u)) =
          (T (lp.single p (1 : G) (1 : 𝕜))) u *
            (S (lp.single p (1 : G) (1 : 𝕜))) (w * u⁻¹ * h⁻¹) := by
      intro u
      change (S (leftRegularCLM 𝕜 G p h (lp.single p u
        ((T (lp.single p (1 : G) (1 : 𝕜))) u)))) w = _
      rw [leftRegularCLM_single]
      have h1 : lp.single p (h * u) ((T (lp.single p (1 : G) (1 : 𝕜))) u) =
          (T (lp.single p (1 : G) (1 : 𝕜))) u •
            rightRegularCLM 𝕜 G p (h * u)⁻¹ (lp.single p (1 : G) (1 : 𝕜)) := by
        rw [rightRegularCLM_single, inv_inv, one_mul, ← lp.single_smul, smul_eq_mul, mul_one]
      rw [h1, map_smul]
      have hcomm := congr_arg (fun f : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p ↦
        f (lp.single p (1 : G) (1 : 𝕜))) (hS_comm (h * u)⁻¹)
      change rightRegularCLM 𝕜 G p (h * u)⁻¹ (S (lp.single p (1 : G) (1 : 𝕜))) =
        S (rightRegularCLM 𝕜 G p (h * u)⁻¹ (lp.single p (1 : G) (1 : 𝕜))) at hcomm
      rw [← hcomm]
      simp [mul_assoc]
    have hRHS :
        HasSum (fun u : G ↦
            (T (lp.single p (1 : G) (1 : 𝕜))) u *
              (S (lp.single p (1 : G) (1 : 𝕜))) (w * u⁻¹ * h⁻¹))
          ((S (T (lp.single p h (1 : 𝕜)))) w) := by
      simpa only [hRHS_val, hRHS_term] using hRHS_sum
    let e : G ≃ G :=
      { toFun := fun g ↦ h⁻¹ * g⁻¹ * w
        invFun := fun u ↦ w * u⁻¹ * h⁻¹
        left_inv := fun g ↦ by simp [mul_assoc]
        right_inv := fun u ↦ by simp [mul_assoc] }
    have hRHS' :
        HasSum (fun g : G ↦
            (S (lp.single p (1 : G) (1 : 𝕜))) g *
              (T (lp.single p (1 : G) (1 : 𝕜))) (h⁻¹ * g⁻¹ * w))
          ((S (T (lp.single p h (1 : 𝕜)))) w) := by
      have hre := e.hasSum_iff.mpr hRHS
      have hfun :
          (fun g : G ↦
              (S (lp.single p (1 : G) (1 : 𝕜))) g *
                (T (lp.single p (1 : G) (1 : 𝕜))) (h⁻¹ * g⁻¹ * w)) =
            (fun u : G ↦
              (T (lp.single p (1 : G) (1 : 𝕜))) u *
                (S (lp.single p (1 : G) (1 : 𝕜))) (w * u⁻¹ * h⁻¹)) ∘ e := by
        funext g
        simp only [Function.comp_apply]
        have hinv : w * (e g)⁻¹ * h⁻¹ = g := e.left_inv g
        rw [hinv, mul_comm]
        rfl
      rwa [hfun]
    exact hLHS.unique hRHS'
  refine lp.ext_continuousLinearMap hp fun h ↦ ?_
  refine ContinuousLinearMap.ext fun c ↦ ?_
  change S (T (lp.single (E := fun _ : G ↦ 𝕜) p h c)) =
    T (S (lp.single (E := fun _ : G ↦ 𝕜) p h c))
  have hc : lp.single (E := fun _ : G ↦ 𝕜) p h c =
      c • lp.single (E := fun _ : G ↦ 𝕜) p h (1 : 𝕜) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [hc, map_smul, map_smul, map_smul, map_smul, hTS_single h]

/-- Commutation theorem: for any group `G` and `1 ≤ p < ∞`, the commutant of the $p$-left regular
representation equals the double commutant of the $p$-right regular representation. -/
theorem centralizer_leftRegularRange_eq_doubleCentralizer_rightRegularRange (hp : p ≠ ⊤) :
    Set.centralizer (leftRegularRange 𝕜 G p) =
      Set.centralizer (Set.centralizer (rightRegularRange 𝕜 G p)) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro T hT S hS
    exact commute_of_mem_centralizer_left_right 𝕜 G p hp hT hS
  · exact Set.centralizer_subset (leftRegularRange_subset_centralizer_rightRegularRange 𝕜 G p)

/-- Commutation theorem: for any group `G` and `1 ≤ p < ∞`, the commutant of the $p$-right regular
representation equals the double commutant of the $p$-left regular representation. -/
theorem centralizer_rightRegularRange_eq_doubleCentralizer_leftRegularRange (hp : p ≠ ⊤) :
    Set.centralizer (rightRegularRange 𝕜 G p) =
      Set.centralizer (Set.centralizer (leftRegularRange 𝕜 G p)) := by
  rw [centralizer_leftRegularRange_eq_doubleCentralizer_rightRegularRange 𝕜 G p hp,
    Set.centralizer_centralizer_centralizer]

end Commutation

section DoubleCentralizerIso

variable (𝕜 G : Type*) (p : ℝ≥0∞) [NontriviallyNormedField 𝕜] [Group G] [Fact (1 ≤ p)]

/-- The double commutant $\rho(G)''$ of the $p$-right regular representation as a `𝕜`-subalgebra of
continuous linear endomorphisms on `lp (fun _ : G ↦ 𝕜) p`. -/
noncomputable def rightDoubleCentralizer :
    Subalgebra 𝕜 (lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p) :=
  Subalgebra.centralizer 𝕜 (Subalgebra.centralizer 𝕜 (rightRegularRange 𝕜 G p) : Set _)

theorem rightDoubleCentralizer_def :
    rightDoubleCentralizer 𝕜 G p =
      Subalgebra.centralizer 𝕜 (Subalgebra.centralizer 𝕜 (rightRegularRange 𝕜 G p) : Set _) := by
  rfl

/-- The double commutant $\lambda(G)''$ of the $p$-left regular representation as a `𝕜`-subalgebra
of continuous linear endomorphisms on `lp (fun _ : G ↦ 𝕜) p`. -/
noncomputable def leftDoubleCentralizer :
    Subalgebra 𝕜 (lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p) :=
  Subalgebra.centralizer 𝕜 (Subalgebra.centralizer 𝕜 (leftRegularRange 𝕜 G p) : Set _)

theorem leftDoubleCentralizer_def :
    leftDoubleCentralizer 𝕜 G p =
      Subalgebra.centralizer 𝕜 (Subalgebra.centralizer 𝕜 (leftRegularRange 𝕜 G p) : Set _) := by
  rfl

@[simp, grind =]
theorem mem_rightDoubleCentralizer_iff
    {A : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p} :
    A ∈ rightDoubleCentralizer 𝕜 G p ↔
      A ∈ Set.centralizer (Set.centralizer (rightRegularRange 𝕜 G p)) :=
  Iff.rfl

@[simp, grind =]
theorem mem_leftDoubleCentralizer_iff
    {B : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p} :
    B ∈ leftDoubleCentralizer 𝕜 G p ↔
      B ∈ Set.centralizer (Set.centralizer (leftRegularRange 𝕜 G p)) :=
  Iff.rfl

/-- Every $p$-right regular operator belongs to the double commutant `rightDoubleCentralizer`. -/
theorem rightRegularCLM_mem_rightDoubleCentralizer (g : G) :
    rightRegularCLM 𝕜 G p g ∈ rightDoubleCentralizer 𝕜 G p :=
  Set.subset_centralizer_centralizer ⟨g, rfl⟩

/-- Every $p$-left regular operator belongs to the double commutant `leftDoubleCentralizer`. -/
theorem leftRegularCLM_mem_leftDoubleCentralizer (g : G) :
    leftRegularCLM 𝕜 G p g ∈ leftDoubleCentralizer 𝕜 G p :=
  Set.subset_centralizer_centralizer ⟨g, rfl⟩

private lemma invCLM_conj_mem_leftDoubleCentralizer (hp : p ≠ ⊤)
    {A : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p}
    (hA : A ∈ rightDoubleCentralizer 𝕜 G p) :
    invCLM 𝕜 G p * A * invCLM 𝕜 G p ∈ leftDoubleCentralizer 𝕜 G p := by
  rw [mem_leftDoubleCentralizer_iff,
    ← centralizer_rightRegularRange_eq_doubleCentralizer_leftRegularRange 𝕜 G p hp]
  rw [mem_rightDoubleCentralizer_iff,
    ← centralizer_leftRegularRange_eq_doubleCentralizer_rightRegularRange 𝕜 G p hp] at hA
  rintro _ ⟨g, rfl⟩
  have hAg : leftRegularCLM 𝕜 G p g * A = A * leftRegularCLM 𝕜 G p g := hA _ ⟨g, rfl⟩
  calc
    rightRegularCLM 𝕜 G p g * (invCLM 𝕜 G p * A * invCLM 𝕜 G p)
        = (invCLM 𝕜 G p * leftRegularCLM 𝕜 G p g * invCLM 𝕜 G p) *
            (invCLM 𝕜 G p * A * invCLM 𝕜 G p) := by
          rw [invCLM_conj_leftRegularCLM]
    _ = invCLM 𝕜 G p * leftRegularCLM 𝕜 G p g * (invCLM 𝕜 G p * invCLM 𝕜 G p) * A *
          invCLM 𝕜 G p := by
          simp only [mul_assoc]
    _ = invCLM 𝕜 G p * (leftRegularCLM 𝕜 G p g * A) * invCLM 𝕜 G p := by
          rw [invCLM_mul_self, mul_one]
          simp only [mul_assoc]
    _ = invCLM 𝕜 G p * (A * leftRegularCLM 𝕜 G p g) * invCLM 𝕜 G p := by
          rw [hAg]
    _ = invCLM 𝕜 G p * A * (invCLM 𝕜 G p * invCLM 𝕜 G p) * leftRegularCLM 𝕜 G p g *
          invCLM 𝕜 G p := by
          rw [invCLM_mul_self, mul_one]
          simp only [mul_assoc]
    _ = (invCLM 𝕜 G p * A * invCLM 𝕜 G p) *
          (invCLM 𝕜 G p * leftRegularCLM 𝕜 G p g * invCLM 𝕜 G p) := by
          simp only [mul_assoc]
    _ = (invCLM 𝕜 G p * A * invCLM 𝕜 G p) * rightRegularCLM 𝕜 G p g := by
          rw [invCLM_conj_leftRegularCLM]

private lemma invCLM_conj_mem_rightDoubleCentralizer (hp : p ≠ ⊤)
    {B : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p}
    (hB : B ∈ leftDoubleCentralizer 𝕜 G p) :
    invCLM 𝕜 G p * B * invCLM 𝕜 G p ∈ rightDoubleCentralizer 𝕜 G p := by
  rw [mem_rightDoubleCentralizer_iff,
    ← centralizer_leftRegularRange_eq_doubleCentralizer_rightRegularRange 𝕜 G p hp]
  rw [mem_leftDoubleCentralizer_iff,
    ← centralizer_rightRegularRange_eq_doubleCentralizer_leftRegularRange 𝕜 G p hp] at hB
  rintro _ ⟨g, rfl⟩
  have hBg : rightRegularCLM 𝕜 G p g * B = B * rightRegularCLM 𝕜 G p g := hB _ ⟨g, rfl⟩
  calc
    leftRegularCLM 𝕜 G p g * (invCLM 𝕜 G p * B * invCLM 𝕜 G p)
        = (invCLM 𝕜 G p * rightRegularCLM 𝕜 G p g * invCLM 𝕜 G p) *
            (invCLM 𝕜 G p * B * invCLM 𝕜 G p) := by
          rw [invCLM_conj_rightRegularCLM]
    _ = invCLM 𝕜 G p * rightRegularCLM 𝕜 G p g * (invCLM 𝕜 G p * invCLM 𝕜 G p) * B *
          invCLM 𝕜 G p := by
          simp only [mul_assoc]
    _ = invCLM 𝕜 G p * (rightRegularCLM 𝕜 G p g * B) * invCLM 𝕜 G p := by
          rw [invCLM_mul_self, mul_one]
          simp only [mul_assoc]
    _ = invCLM 𝕜 G p * (B * rightRegularCLM 𝕜 G p g) * invCLM 𝕜 G p := by
          rw [hBg]
    _ = invCLM 𝕜 G p * B * (invCLM 𝕜 G p * invCLM 𝕜 G p) * rightRegularCLM 𝕜 G p g *
          invCLM 𝕜 G p := by
          rw [invCLM_mul_self, mul_one]
          simp only [mul_assoc]
    _ = (invCLM 𝕜 G p * B * invCLM 𝕜 G p) *
          (invCLM 𝕜 G p * rightRegularCLM 𝕜 G p g * invCLM 𝕜 G p) := by
          simp only [mul_assoc]
    _ = (invCLM 𝕜 G p * B * invCLM 𝕜 G p) * leftRegularCLM 𝕜 G p g := by
          rw [invCLM_conj_rightRegularCLM]

/-- For any group `G` and `1 ≤ p < ∞`, conjugation by the coordinate-inversion involution `J`
gives a `𝕜`-algebra isomorphism `Φ : ρ(G)'' ≃ₐ[𝕜] λ(G)''`, `A ↦ J A J`, with inverse
`B ↦ J B J`. -/
noncomputable def invConjAlgEquiv (hp : p ≠ ⊤) :
    rightDoubleCentralizer 𝕜 G p ≃ₐ[𝕜] leftDoubleCentralizer 𝕜 G p where
  toFun A := ⟨invCLM 𝕜 G p * A * invCLM 𝕜 G p,
    invCLM_conj_mem_leftDoubleCentralizer 𝕜 G p hp A.2⟩
  invFun B := ⟨invCLM 𝕜 G p * B * invCLM 𝕜 G p,
    invCLM_conj_mem_rightDoubleCentralizer 𝕜 G p hp B.2⟩
  left_inv A := by
    apply Subtype.ext
    change invCLM 𝕜 G p * (invCLM 𝕜 G p * (A : _ →L[𝕜] _) * invCLM 𝕜 G p) * invCLM 𝕜 G p =
      (A : _ →L[𝕜] _)
    calc
      invCLM 𝕜 G p * (invCLM 𝕜 G p * (A : _ →L[𝕜] _) * invCLM 𝕜 G p) * invCLM 𝕜 G p
          = (invCLM 𝕜 G p * invCLM 𝕜 G p) * (A : _ →L[𝕜] _) * (invCLM 𝕜 G p * invCLM 𝕜 G p) := by
            simp only [mul_assoc]
      _ = (A : _ →L[𝕜] _) := by rw [invCLM_mul_self, one_mul, mul_one]
  right_inv B := by
    apply Subtype.ext
    change invCLM 𝕜 G p * (invCLM 𝕜 G p * (B : _ →L[𝕜] _) * invCLM 𝕜 G p) * invCLM 𝕜 G p =
      (B : _ →L[𝕜] _)
    calc
      invCLM 𝕜 G p * (invCLM 𝕜 G p * (B : _ →L[𝕜] _) * invCLM 𝕜 G p) * invCLM 𝕜 G p
          = (invCLM 𝕜 G p * invCLM 𝕜 G p) * (B : _ →L[𝕜] _) * (invCLM 𝕜 G p * invCLM 𝕜 G p) := by
            simp only [mul_assoc]
      _ = (B : _ →L[𝕜] _) := by rw [invCLM_mul_self, one_mul, mul_one]
  map_mul' A₁ A₂ := by
    apply Subtype.ext
    change invCLM 𝕜 G p * ((A₁ : _ →L[𝕜] _) * (A₂ : _ →L[𝕜] _)) * invCLM 𝕜 G p =
      (invCLM 𝕜 G p * (A₁ : _ →L[𝕜] _) * invCLM 𝕜 G p) *
        (invCLM 𝕜 G p * (A₂ : _ →L[𝕜] _) * invCLM 𝕜 G p)
    calc
      invCLM 𝕜 G p * ((A₁ : _ →L[𝕜] _) * (A₂ : _ →L[𝕜] _)) * invCLM 𝕜 G p
          = invCLM 𝕜 G p * (A₁ : _ →L[𝕜] _) * (invCLM 𝕜 G p * invCLM 𝕜 G p) * (A₂ : _ →L[𝕜] _) *
              invCLM 𝕜 G p := by
            rw [invCLM_mul_self, mul_one]
            simp only [mul_assoc]
      _ = (invCLM 𝕜 G p * (A₁ : _ →L[𝕜] _) * invCLM 𝕜 G p) *
            (invCLM 𝕜 G p * (A₂ : _ →L[𝕜] _) * invCLM 𝕜 G p) := by
            simp only [mul_assoc]
  map_add' A₁ A₂ := by
    apply Subtype.ext
    change invCLM 𝕜 G p * ((A₁ : _ →L[𝕜] _) + (A₂ : _ →L[𝕜] _)) * invCLM 𝕜 G p =
      invCLM 𝕜 G p * (A₁ : _ →L[𝕜] _) * invCLM 𝕜 G p +
        invCLM 𝕜 G p * (A₂ : _ →L[𝕜] _) * invCLM 𝕜 G p
    rw [mul_add, add_mul]
  commutes' r := by
    apply Subtype.ext
    change invCLM 𝕜 G p * algebraMap 𝕜 _ r * invCLM 𝕜 G p = algebraMap 𝕜 _ r
    rw [← Algebra.commutes, mul_assoc, invCLM_mul_self, mul_one]

@[simp, grind =]
theorem coe_invConjAlgEquiv (hp : p ≠ ⊤) (A : rightDoubleCentralizer 𝕜 G p) :
    (invConjAlgEquiv 𝕜 G p hp A : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p) =
      invCLM 𝕜 G p * (A : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p) * invCLM 𝕜 G p := by
  rfl

@[simp, grind =]
theorem coe_invConjAlgEquiv_symm (hp : p ≠ ⊤) (B : leftDoubleCentralizer 𝕜 G p) :
    ((invConjAlgEquiv 𝕜 G p hp).symm B : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p) =
      invCLM 𝕜 G p * (B : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p) * invCLM 𝕜 G p := by
  rfl

private lemma isUnit_invCLM_conj_iff
    {T : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p} :
    IsUnit (invCLM 𝕜 G p * T * invCLM 𝕜 G p) ↔ IsUnit T := by
  have hJ : IsUnit (invCLM 𝕜 G p) :=
    isUnit_iff_exists.mpr ⟨invCLM 𝕜 G p, invCLM_mul_self 𝕜 G p, invCLM_mul_self 𝕜 G p⟩
  constructor
  · intro h
    have h' : IsUnit (invCLM 𝕜 G p * (invCLM 𝕜 G p * T * invCLM 𝕜 G p) * invCLM 𝕜 G p) :=
      (hJ.mul h).mul hJ
    have heq : invCLM 𝕜 G p * (invCLM 𝕜 G p * T * invCLM 𝕜 G p) * invCLM 𝕜 G p = T := by
      calc
        invCLM 𝕜 G p * (invCLM 𝕜 G p * T * invCLM 𝕜 G p) * invCLM 𝕜 G p
            = (invCLM 𝕜 G p * invCLM 𝕜 G p) * T * (invCLM 𝕜 G p * invCLM 𝕜 G p) := by
              simp only [mul_assoc]
        _ = T := by rw [invCLM_mul_self, one_mul, mul_one]
    rwa [heq] at h'
  · intro h
    exact (hJ.mul h).mul hJ

private lemma isometry_invCLM_conj_iff
    {T : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p} :
    Isometry (invCLM 𝕜 G p * T * invCLM 𝕜 G p) ↔ Isometry T := by
  have hJ : Isometry (invCLM 𝕜 G p) := (invEquiv 𝕜 G p).isometry
  constructor
  · intro h
    have h' : Isometry (invCLM 𝕜 G p ∘ (invCLM 𝕜 G p * T * invCLM 𝕜 G p) ∘ invCLM 𝕜 G p) :=
      hJ.comp (h.comp hJ)
    have heq : (invCLM 𝕜 G p ∘ (invCLM 𝕜 G p * T * invCLM 𝕜 G p) ∘ invCLM 𝕜 G p :
        lp (fun _ : G ↦ 𝕜) p → lp (fun _ : G ↦ 𝕜) p) = T := by
      funext a
      change (invCLM 𝕜 G p * (invCLM 𝕜 G p * T * invCLM 𝕜 G p) * invCLM 𝕜 G p) a = T a
      calc
        (invCLM 𝕜 G p * (invCLM 𝕜 G p * T * invCLM 𝕜 G p) * invCLM 𝕜 G p) a
            = ((invCLM 𝕜 G p * invCLM 𝕜 G p) * T * (invCLM 𝕜 G p * invCLM 𝕜 G p)) a := by
              simp only [mul_assoc]
        _ = T a := by rw [invCLM_mul_self, one_mul, mul_one]
    rwa [heq] at h'
  · intro h
    exact hJ.comp (h.comp hJ)

/-- An operator `U ∈ ρ(G)''` is invertible in the endomorphism algebra of `lp (fun _ : G ↦ 𝕜) p`
if and only if its image `invConjAlgEquiv 𝕜 G p hp U ∈ λ(G)''` is invertible. -/
theorem isUnit_invConjAlgEquiv_iff (hp : p ≠ ⊤) (U : rightDoubleCentralizer 𝕜 G p) :
    IsUnit (invConjAlgEquiv 𝕜 G p hp U :
        lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p) ↔
      IsUnit (U : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p) := by
  rw [coe_invConjAlgEquiv]
  exact isUnit_invCLM_conj_iff 𝕜 G p

/-- An operator `U ∈ ρ(G)''` is an isometry on `lp (fun _ : G ↦ 𝕜) p` if and only if its image
`invConjAlgEquiv 𝕜 G p hp U ∈ λ(G)''` is an isometry. -/
theorem isometry_invConjAlgEquiv_iff (hp : p ≠ ⊤) (U : rightDoubleCentralizer 𝕜 G p) :
    Isometry (invConjAlgEquiv 𝕜 G p hp U :
        lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p) ↔
      Isometry (U : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p) := by
  rw [coe_invConjAlgEquiv]
  exact isometry_invCLM_conj_iff 𝕜 G p

/-- An operator `V ∈ λ(G)''` is invertible in the endomorphism algebra of `lp (fun _ : G ↦ 𝕜) p`
if and only if its preimage `(invConjAlgEquiv 𝕜 G p hp).symm V ∈ ρ(G)''` is invertible. -/
theorem isUnit_invConjAlgEquiv_symm_iff (hp : p ≠ ⊤) (V : leftDoubleCentralizer 𝕜 G p) :
    IsUnit ((invConjAlgEquiv 𝕜 G p hp).symm V :
        lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p) ↔
      IsUnit (V : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p) := by
  rw [coe_invConjAlgEquiv_symm]
  exact isUnit_invCLM_conj_iff 𝕜 G p

/-- An operator `V ∈ λ(G)''` is an isometry on `lp (fun _ : G ↦ 𝕜) p` if and only if its preimage
`(invConjAlgEquiv 𝕜 G p hp).symm V ∈ ρ(G)''` is an isometry. -/
theorem isometry_invConjAlgEquiv_symm_iff (hp : p ≠ ⊤) (V : leftDoubleCentralizer 𝕜 G p) :
    Isometry ((invConjAlgEquiv 𝕜 G p hp).symm V :
        lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p) ↔
      Isometry (V : lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p) := by
  rw [coe_invConjAlgEquiv_symm]
  exact isometry_invCLM_conj_iff 𝕜 G p

/-- Under `invConjAlgEquiv`, the $p$-right regular operator `rightRegularCLM 𝕜 G p g` maps to the
$p$-left regular operator `leftRegularCLM 𝕜 G p g`. -/
@[grind =]
theorem invConjAlgEquiv_rightRegularCLM (hp : p ≠ ⊤) (g : G) :
    (invConjAlgEquiv 𝕜 G p hp
        ⟨rightRegularCLM 𝕜 G p g, rightRegularCLM_mem_rightDoubleCentralizer 𝕜 G p g⟩ :
        lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p) =
      leftRegularCLM 𝕜 G p g := by
  rw [coe_invConjAlgEquiv]
  exact invCLM_conj_rightRegularCLM 𝕜 G p g

/-- Under `(invConjAlgEquiv).symm`, the $p$-left regular operator `leftRegularCLM 𝕜 G p g` maps to
the $p$-right regular operator `rightRegularCLM 𝕜 G p g`. -/
@[grind =]
theorem invConjAlgEquiv_symm_leftRegularCLM (hp : p ≠ ⊤) (g : G) :
    ((invConjAlgEquiv 𝕜 G p hp).symm
        ⟨leftRegularCLM 𝕜 G p g, leftRegularCLM_mem_leftDoubleCentralizer 𝕜 G p g⟩ :
        lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p) =
      rightRegularCLM 𝕜 G p g := by
  rw [coe_invConjAlgEquiv_symm]
  exact invCLM_conj_leftRegularCLM 𝕜 G p g

end DoubleCentralizerIso

section NonVacuityWitness

/-- Concrete non-vacuity witness on the non-abelian group `Equiv.Perm (Fin 3)` over `ℝ` with
`p = 2`: the group is non-abelian, and `invConjAlgEquiv` sends every $2$-right regular operator to
the corresponding $2$-left regular operator while preserving invertibility and isometry. -/
theorem invConjAlgEquiv_permFin3_witness :
    (∃ σ τ : Equiv.Perm (Fin 3), σ * τ ≠ τ * σ) ∧
      ∀ g : Equiv.Perm (Fin 3),
        (invConjAlgEquiv ℝ (Equiv.Perm (Fin 3)) 2 (by simp)
            ⟨rightRegularCLM ℝ (Equiv.Perm (Fin 3)) 2 g,
              rightRegularCLM_mem_rightDoubleCentralizer ℝ (Equiv.Perm (Fin 3)) 2 g⟩ :
            lp (fun _ : Equiv.Perm (Fin 3) ↦ ℝ) 2 →L[ℝ]
              lp (fun _ : Equiv.Perm (Fin 3) ↦ ℝ) 2) =
          leftRegularCLM ℝ (Equiv.Perm (Fin 3)) 2 g ∧
        IsUnit (leftRegularCLM ℝ (Equiv.Perm (Fin 3)) 2 g) ∧
        Isometry (leftRegularCLM ℝ (Equiv.Perm (Fin 3)) 2 g) := by
  constructor
  · refine ⟨Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2, ?_⟩
    intro h
    have h0 := congr_arg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at h0
  · intro g
    refine ⟨invConjAlgEquiv_rightRegularCLM ℝ (Equiv.Perm (Fin 3)) 2 (by simp) g, ?_, ?_⟩
    · refine isUnit_iff_exists.mpr ⟨leftRegularCLM ℝ (Equiv.Perm (Fin 3)) 2 g⁻¹, ?_, ?_⟩
      · rw [leftRegularCLM_mul, mul_inv_cancel, leftRegularCLM_one]
      · rw [leftRegularCLM_mul, inv_mul_cancel, leftRegularCLM_one]
    · exact (leftRegularRep ℝ (Equiv.Perm (Fin 3)) 2 g).isometry

end NonVacuityWitness

end

end Papers.arxiv_2305_01499
