module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Wilkinson, "Weyl Group Representation
   of Billiard Trajectories for One-dimensional Hard Sphere Dynamics", arXiv:2311.00446 (v1),
   https://arxiv.org/abs/2311.00446. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2311_00446.BilliardUniqueness

/-!
# Weyl Group Representation on $\mathcal{Q}_r$ and $\mathcal{P}_r$ (`arXiv:2311.00446v1`)

Formalizes Corollary 3.2 on the ordered hard-sphere component $\mathcal{Q}_r$ (Eq. (50)) and
Theorem 1.1 (`\label{mainres}`, Eqs. (4)--(5)) and Eq. (7) on the full hard-sphere configuration
table $\mathcal{P}_r$ for Mark Wilkinson's preprint
*Weyl Group Representation of Billiard Trajectories for One-dimensional Hard Sphere Dynamics*
(`arXiv:2311.00446v1`).

## Main declarations

* `orderedWeylRawTrajectory`, `orderedWeylTrajectory`, `orderedWeylTrajectory_eq_sum_of_notMem`,
  `tendsto_orderedWeylRawTrajectory`, `orderedWeylTrajectory_isBilliardTrajectory`,
  `orderedWeylTrajectory_conservesMomentumAndEnergy`, `orderedWeylTrajectory_isLocalCollision`,
  `orderedWeylTrajectory_initial`, `orderedCollisionTimes_eq`,
  `orderedBilliardTrajectory_unique`, `orderedBilliardTrajectory_existsUnique`:
  Theorem 1.1 and Corollary 3.2 on $\mathcal{Q}_r$.
* `hardSphereWeylTrajectory`, `hardSphereWeylTrajectory_eq_of_mem`,
  `hardSphereWeylTrajectory_eq_sum_of_notMem`, `hardSphereWeylTrajectory_isBilliardTrajectory`,
  `hardSphereWeylTrajectory_conservesMomentumAndEnergy`,
  `hardSphereWeylTrajectory_isLocalCollision`, `hardSphereWeylTrajectory_initial`,
  `hardSphereCollisionTimes_weylTrajectory_eq`, `hardSphereBilliardTrajectory_unique`,
  `hardSphereBilliardTrajectory_existsUnique`: Eq. (7) and full-table representation on
  $\mathcal{P}_r$.

## Source correspondence

* Section 3, Corollary 3.2 (Eq. (50)) and Section 1.1, Theorem 1.1 (`\label{mainres}`,
  Eqs. (4)--(5)): `orderedWeylRawTrajectory`, `orderedWeylTrajectory`,
  `orderedWeylTrajectory_eq_sum_of_notMem`, `tendsto_orderedWeylRawTrajectory`,
  `orderedWeylTrajectory_isBilliardTrajectory`, `orderedWeylTrajectory_conservesMomentumAndEnergy`,
  `orderedWeylTrajectory_isLocalCollision`, `orderedWeylTrajectory_initial`,
  `orderedCollisionTimes_eq`, `orderedBilliardTrajectory_unique`,
  `orderedBilliardTrajectory_existsUnique`.
* Section 1.1, Eq. (7): `hardSphereWeylTrajectory`, `hardSphereWeylTrajectory_eq_of_mem`,
  `hardSphereWeylTrajectory_eq_sum_of_notMem`, `hardSphereWeylTrajectory_isBilliardTrajectory`,
  `hardSphereWeylTrajectory_conservesMomentumAndEnergy`,
  `hardSphereWeylTrajectory_isLocalCollision`, `hardSphereWeylTrajectory_initial`,
  `hardSphereCollisionTimes_weylTrajectory_eq`, `hardSphereBilliardTrajectory_unique`,
  `hardSphereBilliardTrajectory_existsUnique`.

## Formalization Notes

* Uses the repaired shift scaling $S_{2r}$ (replacing the preprint's $S_r$) and repaired bundle
  decomposition $T\mathcal{P}_r = \bigsqcup_{\pi \in \mathfrak{s}(N)}
  (\pi \circ S_{2r}, \pi)(T\mathcal{Q})$, restricts the explicit Weyl-sum representation away
  from collision times, and includes contact locality (`hardSphereIsLocalCollision`) for $N \ge 3$;
  see `Papers/arxiv_2311_00446/Errata.lean` and `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2311_00446

open scoped Topology

public section

/-- Unextended shifted Weyl-sum map on $\mathcal{Q}_r$. -/
noncomputable def orderedWeylRawTrajectory (N : ℕ) (r : ℝ)
    (Z₀ : ConfigSpace N × ConfigSpace N) (t : ℝ) : ConfigSpace N :=
  ∑ g : weylGroupA N,
    Set.indicator ((weylAction N g).symm '' fundamentalChamber N)
      (fun _ => shiftMap N (2 * r)
        (weylAction N g (shiftMap N (-(2 * r)) Z₀.1 + t • Z₀.2)))
      (shiftMap N (-(2 * r)) Z₀.1 + t • Z₀.2)

/-- Weyl-group representation trajectory on the ordered hard-sphere component $\mathcal{Q}_r$. -/
noncomputable def orderedWeylTrajectory (N : ℕ) (r : ℝ)
    (Z₀ : ConfigSpace N × ConfigSpace N) (t : ℝ) : ConfigSpace N :=
  shiftMap N (2 * r) (weylTrajectory N (shiftMap N (-(2 * r)) Z₀.1, Z₀.2) t)

/-- Off the discontinuity set, `orderedWeylTrajectory` equals the shifted Weyl sum. -/
theorem orderedWeylTrajectory_eq_sum_of_notMem {N : ℕ} {r : ℝ}
    {Z₀ : ConfigSpace N × ConfigSpace N} {t : ℝ}
    (ht : t ∉ discontinuitySet N (shiftMap N (-(2 * r)) Z₀.1, Z₀.2)) :
    orderedWeylTrajectory N r Z₀ t =
      ∑ g : weylGroupA N,
        Set.indicator ((weylAction N g).symm '' fundamentalChamber N)
          (fun _ => shiftMap N (2 * r)
            (weylAction N g (shiftMap N (-(2 * r)) Z₀.1 + t • Z₀.2)))
          (shiftMap N (-(2 * r)) Z₀.1 + t • Z₀.2) := by
  rw [orderedWeylTrajectory, weylTrajectory_eq_raw_of_notMem ht, weylRawTrajectory_def]
  by_cases hex : ∃ g : weylGroupA N,
      shiftMap N (-(2 * r)) Z₀.1 + t • Z₀.2 ∈ (weylAction N g).symm '' fundamentalChamber N
  · obtain ⟨g, hg⟩ := hex
    have hsum1 :
        (∑ c : weylGroupA N,
          Set.indicator ((weylAction N c).symm '' fundamentalChamber N) (weylAction N c)
            (shiftMap N (-(2 * r)) Z₀.1 + t • Z₀.2)) =
          weylAction N g (shiftMap N (-(2 * r)) Z₀.1 + t • Z₀.2) := by
      refine (Finset.sum_eq_single_of_mem g (Finset.mem_univ g) fun h _ hne => ?_).trans
        (Set.indicator_of_mem hg _)
      have hnot : shiftMap N (-(2 * r)) Z₀.1 + t • Z₀.2 ∉
          (weylAction N h).symm '' fundamentalChamber N :=
        Set.disjoint_left.mp (pairwiseDisjoint_weylChambers N hne.symm) hg
      exact Set.indicator_of_notMem hnot _
    have hsum2 :
        (∑ c : weylGroupA N,
          Set.indicator ((weylAction N c).symm '' fundamentalChamber N)
            (fun _ => shiftMap N (2 * r)
              (weylAction N c (shiftMap N (-(2 * r)) Z₀.1 + t • Z₀.2)))
            (shiftMap N (-(2 * r)) Z₀.1 + t • Z₀.2)) =
          shiftMap N (2 * r) (weylAction N g (shiftMap N (-(2 * r)) Z₀.1 + t • Z₀.2)) := by
      refine (Finset.sum_eq_single_of_mem g (Finset.mem_univ g) fun h _ hne => ?_).trans
        (Set.indicator_of_mem hg _)
      have hnot : shiftMap N (-(2 * r)) Z₀.1 + t • Z₀.2 ∉
          (weylAction N h).symm '' fundamentalChamber N :=
        Set.disjoint_left.mp (pairwiseDisjoint_weylChambers N hne.symm) hg
      exact Set.indicator_of_notMem hnot _
    rw [hsum1, hsum2]
  · push Not at hex
    exfalso
    have ht' : shiftMap N (-(2 * r)) Z₀.1 + t • Z₀.2 ∉ hyperplanePencil N := by
      simpa [discontinuitySet_def] using ht
    obtain ⟨g, hg, _⟩ := existsUnique_weyl_chamber ht'
    exact hex g hg

/-- Removable discontinuities on $\mathcal{Q}_r$: the shifted Weyl sum `orderedWeylRawTrajectory`
converges along the punctured neighborhood $\mathcal{N}_{\neq}(\tau)$ to
`orderedWeylTrajectory N r Z₀ τ` at every $\tau \in \mathbb{R}$. -/
theorem tendsto_orderedWeylRawTrajectory {N : ℕ} {r : ℝ}
    {Z₀ : ConfigSpace N × ConfigSpace N} (hZ₀ : Z₀ ∈ orderedGoodInitialData N r) (τ : ℝ) :
    Filter.Tendsto (orderedWeylRawTrajectory N r Z₀) (𝓝[≠] τ)
      (𝓝 (orderedWeylTrajectory N r Z₀ τ)) := by
  let W₀ : ConfigSpace N × ConfigSpace N := (shiftMap N (-(2 * r)) Z₀.1, Z₀.2)
  have hW₀ : W₀ ∈ goodInitialData N := mem_orderedGoodInitialData_iff.mp hZ₀
  have hfin : (discontinuitySet N W₀).Finite := finite_discontinuitySet_of_mem_goodInitialData hW₀
  have hcont : Continuous (orderedWeylTrajectory N r Z₀) :=
    (continuous_shiftMap N (2 * r)).comp (continuous_weylTrajectory hfin)
  have htend : Filter.Tendsto (orderedWeylTrajectory N r Z₀) (𝓝[≠] τ)
      (𝓝 (orderedWeylTrajectory N r Z₀ τ)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : orderedWeylTrajectory N r Z₀ =ᶠ[𝓝[≠] τ] orderedWeylRawTrajectory N r Z₀ := by
    have hopen : IsOpen ((discontinuitySet N W₀) \ {τ})ᶜ :=
      (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl
    have hmem : τ ∈ ((discontinuitySet N W₀) \ {τ})ᶜ := by simp
    filter_upwards [inter_mem_nhdsWithin ({τ}ᶜ) (hopen.mem_nhds hmem)] with s hs
    have hs_not : s ∉ discontinuitySet N W₀ := fun hD => hs.2 ⟨hD, hs.1⟩
    exact orderedWeylTrajectory_eq_sum_of_notMem hs_not
  exact htend.congr' hev

/-- For any trajectory $X$ on $\mathcal{Q}$, shifting by $S_{2r}$ preserves left derivatives. -/
private theorem velocityMap_shiftMap {N : ℕ} (r : ℝ) {X : ℝ → ConfigSpace N}
    (hLR : IsLeftRightDiff X) (t : ℝ) :
    velocityMap (fun s => shiftMap N (2 * r) (X s)) t = velocityMap X t := by
  let cShift : ConfigSpace N := (2 * r) • (∑ i : Fin N, ((i : ℝ) + 1) • basisVec N i)
  have hEq : (fun s => shiftMap N (2 * r) (X s)) = fun s => X s + cShift := by
    funext s; ext k; simp [cShift, shiftMap_apply]; ring
  rw [hEq]
  rcases ((isLeftRightDiff_def X).mp hLR t).1 with ⟨vL, hvL⟩
  have hvL_eq : velocityMap X t = vL := velocityMap_eq_of_hasDerivWithinAt hvL
  have hvL' : HasDerivWithinAt (fun s => X s + cShift) vL (Set.Iic t) t := by
    simpa using hvL.add_const cShift
  rw [hvL_eq, velocityMap_eq_of_hasDerivWithinAt hvL']

/-- For any trajectory $X$ on $\mathcal{Q}$, shifting by $S_{2r}$ preserves right derivatives. -/
private theorem rightVelocityMap_shiftMap {N : ℕ} (r : ℝ) {X : ℝ → ConfigSpace N}
    (hLR : IsLeftRightDiff X) (t : ℝ) :
    rightVelocityMap (fun s => shiftMap N (2 * r) (X s)) t = rightVelocityMap X t := by
  let cShift : ConfigSpace N := (2 * r) • (∑ i : Fin N, ((i : ℝ) + 1) • basisVec N i)
  have hEq : (fun s => shiftMap N (2 * r) (X s)) = fun s => X s + cShift := by
    funext s; ext k; simp [cShift, shiftMap_apply]; ring
  rw [hEq]
  rcases ((isLeftRightDiff_def X).mp hLR t).2 with ⟨vR, hvR⟩
  have hvR_eq : rightVelocityMap X t = vR := rightVelocityMap_eq_of_hasDerivWithinAt hvR
  have hvR' : HasDerivWithinAt (fun s => X s + cShift) vR (Set.Ici t) t := by
    simpa using hvR.add_const cShift
  rw [hvR_eq, rightVelocityMap_eq_of_hasDerivWithinAt hvR']

/-- For $r > 0$ and $Z_0 \in \mathcal{G}_r$, `orderedWeylTrajectory N r Z₀` is a billiard
trajectory on $\mathcal{Q}_r$. -/
theorem orderedWeylTrajectory_isBilliardTrajectory {N : ℕ} {r : ℝ}
    {Z₀ : ConfigSpace N × ConfigSpace N} (hZ₀ : Z₀ ∈ orderedGoodInitialData N r) :
    orderedIsBilliardTrajectory N r (orderedWeylTrajectory N r Z₀) := by
  let W₀ : ConfigSpace N × ConfigSpace N := (shiftMap N (-(2 * r)) Z₀.1, Z₀.2)
  have hW₀ : W₀ ∈ goodInitialData N := mem_orderedGoodInitialData_iff.mp hZ₀
  have hX := weylTrajectory_isBilliardTrajectory hW₀
  rw [isBilliardTrajectory_def] at hX
  rw [orderedIsBilliardTrajectory_def]
  let cShift : ConfigSpace N := (2 * r) • (∑ i : Fin N, ((i : ℝ) + 1) • basisVec N i)
  have hEq : orderedWeylTrajectory N r Z₀ = fun s => weylTrajectory N W₀ s + cShift := by
    funext s; ext k; simp [orderedWeylTrajectory, W₀, cShift, shiftMap_apply]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨hcont, S, hlocS⟩ := (isPiecewiseAffine_def _).mp hX.1
    rw [isPiecewiseAffine_def]
    refine ⟨(continuous_shiftMap N (2 * r)).comp hcont, S, fun t ht => ?_⟩
    obtain ⟨ε, hε, x₀, v₀, haff⟩ := hlocS t ht
    refine ⟨ε, hε, shiftMap N (2 * r) x₀, v₀, fun s hs => ?_⟩
    ext k
    simp [orderedWeylTrajectory, W₀, haff s hs, shiftMap_apply]
    ring
  · rw [isLeftRightDiff_def, hEq]
    intro t
    rcases ((isLeftRightDiff_def _).mp hX.2.1 t) with ⟨⟨vL, hvL⟩, ⟨vR, hvR⟩⟩
    exact ⟨⟨vL, by simpa using hvL.add_const cShift⟩, ⟨vR, by simpa using hvR.add_const cShift⟩⟩
  · intro t
    have ht := hX.2.2.1 t
    rw [← shiftMap_two_mul_image_fundamentalTable]
    exact ⟨weylTrajectory N W₀ t, ht, rfl⟩
  · intro τ hnotdiff
    have hnotdiffX : ¬ DifferentiableAt ℝ (weylTrajectory N W₀) τ := by
      intro hd
      apply hnotdiff
      rw [hEq]
      exact hd.add (differentiableAt_const cShift)
    have hbd := hX.2.2.2 τ hnotdiffX
    rcases mem_tableBoundary_iff.mp hbd with ⟨hQ, hnot_int⟩
    rw [mem_orderedTableBoundary_iff]
    refine ⟨(shiftMap_two_mul_image_fundamentalTable N r) ▸ ⟨weylTrajectory N W₀ τ, hQ, rfl⟩,
      fun hint => hnot_int ?_⟩
    have hpre : (shiftMap N (2 * r)) ⁻¹' orderedHardSphereTable N r = fundamentalTable N := by
      ext Y
      simp only [Set.mem_preimage, mem_orderedHardSphereTable_iff, mem_fundamentalTable_iff,
        shiftMap_apply]
      constructor <;> intro h i j hij <;> linarith [h hij]
    have hmem : weylTrajectory N W₀ τ ∈
        interior ((shiftMap N (2 * r)) ⁻¹' orderedHardSphereTable N r) :=
      preimage_interior_subset_interior_preimage (continuous_shiftMap N (2 * r)) hint
    rwa [hpre] at hmem

/-- For $Z_0 \in \mathcal{G}_r$, `orderedWeylTrajectory N r Z₀` conserves total linear momentum
and kinetic energy. -/
theorem orderedWeylTrajectory_conservesMomentumAndEnergy {N : ℕ} {r : ℝ}
    {Z₀ : ConfigSpace N × ConfigSpace N} (hZ₀ : Z₀ ∈ orderedGoodInitialData N r) :
    ConservesMomentumAndEnergy (orderedWeylTrajectory N r Z₀) := by
  let W₀ : ConfigSpace N × ConfigSpace N := (shiftMap N (-(2 * r)) Z₀.1, Z₀.2)
  have hW₀ : W₀ ∈ goodInitialData N := mem_orderedGoodInitialData_iff.mp hZ₀
  have hLR := ((isBilliardTrajectory_def N _).mp (weylTrajectory_isBilliardTrajectory hW₀)).2.1
  have hmom := weylTrajectory_conservesMomentumAndEnergy hW₀
  rw [conservesMomentumAndEnergy_def] at hmom ⊢
  intro t
  rw [show orderedWeylTrajectory N r Z₀ = fun s => shiftMap N (2 * r) (weylTrajectory N W₀ s)
      from rfl,
    velocityMap_shiftMap r hLR t, velocityMap_shiftMap r hLR 0]
  exact hmom t

/-- For $r > 0$ and $Z_0 \in \mathcal{G}_r$, `orderedWeylTrajectory N r Z₀` satisfies contact
locality. -/
theorem orderedWeylTrajectory_isLocalCollision {N : ℕ} {r : ℝ} (hr : 0 < r)
    {Z₀ : ConfigSpace N × ConfigSpace N} (hZ₀ : Z₀ ∈ orderedGoodInitialData N r) :
    hardSphereIsLocalCollision N r (orderedWeylTrajectory N r Z₀) := by
  let W₀ : ConfigSpace N × ConfigSpace N := (shiftMap N (-(2 * r)) Z₀.1, Z₀.2)
  have hW₀ : W₀ ∈ goodInitialData N := mem_orderedGoodInitialData_iff.mp hZ₀
  have hX := weylTrajectory_isBilliardTrajectory hW₀
  have hLR := ((isBilliardTrajectory_def N _).mp hX).2.1
  have hloc := weylTrajectory_isLocalCollision hW₀
  rw [isLocalCollision_def] at hloc
  rw [hardSphereIsLocalCollision_def]
  intro t k hk
  rw [show orderedWeylTrajectory N r Z₀ = fun s => shiftMap N (2 * r) (weylTrajectory N W₀ s)
      from rfl,
    rightVelocityMap_shiftMap r hLR t, velocityMap_shiftMap r hLR t]
  refine hloc t k fun j hjk heq => ?_
  have hmon := mem_fundamentalTable_iff.mp (((isBilliardTrajectory_def N _).mp hX).2.2.1 t)
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · let m : Fin N := ⟨k.1 - 1, by omega⟩
    have hm1 : m.1 + 1 = k.1 := by simp [m]; omega
    have hmk : m ≠ k := Fin.ne_of_lt (Fin.lt_def.mpr (by simp [m]; omega))
    have hmeq : weylTrajectory N W₀ t m = weylTrajectory N W₀ t k := by
      have hjm : j ≤ m := Fin.le_def.mpr (by simp [m]; omega)
      have hmk_le : m ≤ k := Fin.le_def.mpr (by simp [m])
      exact le_antisymm (hmon hmk_le) (heq ▸ hmon hjm)
    apply hk m hmk
    simp only [orderedWeylTrajectory, W₀, shiftMap_apply, hmeq]
    have hm1_r : ((m : ℕ) + 1 : ℝ) = (k : ℕ) := by exact_mod_cast hm1
    have hdiff : weylTrajectory N W₀ t k + ((m : ℕ) + 1 : ℝ) * (2 * r) -
        (weylTrajectory N W₀ t k + ((k : ℕ) + 1 : ℝ) * (2 * r)) = -(2 * r) := by
      rw [← hm1_r]; ring
    rw [hdiff, abs_neg, abs_of_pos (by linarith)]
  · let m : Fin N := ⟨k.1 + 1, by omega⟩
    have hk1 : k.1 + 1 = m.1 := rfl
    have hmk : m ≠ k := Fin.ne_of_gt (Fin.lt_def.mpr (by simp [m]))
    have hmeq : weylTrajectory N W₀ t m = weylTrajectory N W₀ t k := by
      have hkm : k ≤ m := Fin.le_def.mpr (by simp [m])
      have hmj : m ≤ j := Fin.le_def.mpr (by simp [m]; omega)
      exact le_antisymm ((hmon hmj).trans_eq heq) (hmon hkm)
    apply hk m hmk
    simp only [orderedWeylTrajectory, W₀, shiftMap_apply, hmeq]
    have hk1_r : ((k : ℕ) + 1 : ℝ) = (m : ℕ) := by exact_mod_cast hk1
    have hdiff : weylTrajectory N W₀ t k + ((m : ℕ) + 1 : ℝ) * (2 * r) -
        (weylTrajectory N W₀ t k + ((k : ℕ) + 1 : ℝ) * (2 * r)) = 2 * r := by
      rw [← hk1_r]; ring
    rw [hdiff, abs_of_pos (by linarith)]

/-- For $Z_0 \in \mathcal{G}_r$, `orderedWeylTrajectory N r Z₀` matches the initial datum
$(Z_0.1, Z_0.2)$ at $t = 0$. -/
theorem orderedWeylTrajectory_initial {N : ℕ} {r : ℝ}
    {Z₀ : ConfigSpace N × ConfigSpace N} (hZ₀ : Z₀ ∈ orderedGoodInitialData N r) :
    orderedWeylTrajectory N r Z₀ 0 = Z₀.1 ∧
      velocityMap (orderedWeylTrajectory N r Z₀) 0 = Z₀.2 := by
  let W₀ : ConfigSpace N × ConfigSpace N := (shiftMap N (-(2 * r)) Z₀.1, Z₀.2)
  have hW₀ : W₀ ∈ goodInitialData N := mem_orderedGoodInitialData_iff.mp hZ₀
  have hLR := ((isBilliardTrajectory_def N _).mp (weylTrajectory_isBilliardTrajectory hW₀)).2.1
  have hinit := weylTrajectory_initial hW₀
  refine ⟨?_, ?_⟩
  · simp [orderedWeylTrajectory, show (shiftMap N (-(2 * r)) Z₀.1, Z₀.2) = W₀ from rfl, hinit.1,
      W₀]
  · rw [show orderedWeylTrajectory N r Z₀ = fun s => shiftMap N (2 * r) (weylTrajectory N W₀ s)
        from rfl,
      velocityMap_shiftMap r hLR 0, hinit.2]

/-- For $r > 0$ and $Z_0 \in \mathcal{G}_r$, the hard-sphere collision times of
`orderedWeylTrajectory N r Z₀` coincide with the finite set
`discontinuitySet N (shiftMap N (-(2 * r)) Z₀.1, Z₀.2)`. -/
theorem orderedCollisionTimes_eq {N : ℕ} {r : ℝ} (hr : 0 < r)
    {Z₀ : ConfigSpace N × ConfigSpace N} (hZ₀ : Z₀ ∈ orderedGoodInitialData N r) :
    hardSphereCollisionTimes N r (orderedWeylTrajectory N r Z₀) =
        discontinuitySet N (shiftMap N (-(2 * r)) Z₀.1, Z₀.2) ∧
      (hardSphereCollisionTimes N r (orderedWeylTrajectory N r Z₀)).Finite := by
  let W₀ : ConfigSpace N × ConfigSpace N := (shiftMap N (-(2 * r)) Z₀.1, Z₀.2)
  have hW₀ : W₀ ∈ goodInitialData N := mem_orderedGoodInitialData_iff.mp hZ₀
  have hX := weylTrajectory_isBilliardTrajectory hW₀
  have heq : hardSphereCollisionTimes N r (orderedWeylTrajectory N r Z₀) =
      discontinuitySet N W₀ := by
    rw [← collisionTimes_weylTrajectory_eq hW₀]
    ext t
    rw [mem_hardSphereCollisionTimes_iff, mem_collisionTimes_iff, mem_hardSphereBoundary_iff,
      mem_tableBoundary_iff]
    have hQt := ((isBilliardTrajectory_def N _).mp hX).2.2.1 t
    have hPr : orderedWeylTrajectory N r Z₀ t ∈ hardSphereTable N r :=
      orderedHardSphereTable_subset_hardSphereTable (le_of_lt hr)
        ((shiftMap_two_mul_image_fundamentalTable N r) ▸ ⟨weylTrajectory N W₀ t, hQt, rfl⟩)
    constructor
    · rintro ⟨_, a, b, hab, hdist⟩
      refine ⟨hQt, fun hint => ?_⟩
      rw [interior_fundamentalTable, Set.mem_ofPred_eq] at hint
      have hst : StrictMono (weylTrajectory N W₀ t) := hint
      simp only [orderedWeylTrajectory, shiftMap_apply] at hdist
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hlt_v : weylTrajectory N W₀ t a < weylTrajectory N W₀ t b := hst hlt
        have hab_r : ((a : ℕ) + 1 : ℝ) ≤ (b : ℕ) := by exact_mod_cast (hlt : a.1 + 1 ≤ b.1)
        have hneg : weylTrajectory N W₀ t a + ((a : ℕ) + 1 : ℝ) * (2 * r) -
            (weylTrajectory N W₀ t b + ((b : ℕ) + 1 : ℝ) * (2 * r)) < -(2 * r) := by nlinarith
        rw [abs_of_neg (by linarith)] at hdist
        linarith
      · have hgt_v : weylTrajectory N W₀ t b < weylTrajectory N W₀ t a := hst hgt
        have hba_r : ((b : ℕ) + 1 : ℝ) ≤ (a : ℕ) := by exact_mod_cast (hgt : b.1 + 1 ≤ a.1)
        have hpos : 2 * r < weylTrajectory N W₀ t a + ((a : ℕ) + 1 : ℝ) * (2 * r) -
            (weylTrajectory N W₀ t b + ((b : ℕ) + 1 : ℝ) * (2 * r)) := by nlinarith
        rw [abs_of_pos (by linarith)] at hdist
        linarith
    · rintro ⟨_, hnot_int⟩
      refine ⟨hPr, ?_⟩
      obtain ⟨_, i, hi, heqi⟩ := mem_tableBoundary_iff_exists_adj.mp
        (mem_tableBoundary_iff.mpr ⟨hQt, hnot_int⟩)
      let i' : Fin N := ⟨i.1 + 1, hi⟩
      refine ⟨i, i', Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self i.1)), ?_⟩
      simp only [orderedWeylTrajectory, W₀, shiftMap_apply, heqi, i']
      have hdiff : weylTrajectory N W₀ t ⟨i.1 + 1, hi⟩ + ((i : ℕ) + 1 : ℝ) * (2 * r) -
          (weylTrajectory N W₀ t ⟨i.1 + 1, hi⟩ + ((i.1 + 1 : ℕ) + 1 : ℝ) * (2 * r)) =
            -(2 * r) := by
        push_cast; ring
      rw [hdiff, abs_neg, abs_of_pos (by linarith)]
  exact ⟨heq, heq ▸ finite_discontinuitySet_of_mem_goodInitialData hW₀⟩

/-- `orderedWeylTrajectory N r Z₀` is the unique momentum- and energy-conserving contact-local
billiard trajectory on $\mathcal{Q}_r$ starting at $Z_0 \in \mathcal{G}_r$. -/
theorem orderedBilliardTrajectory_unique {N : ℕ} {r : ℝ} (hr : 0 < r)
    {Z₀ : ConfigSpace N × ConfigSpace N} (hZ₀ : Z₀ ∈ orderedGoodInitialData N r)
    {Y : ℝ → ConfigSpace N}
    (hY : orderedIsBilliardTrajectory N r Y) (hmom : ConservesMomentumAndEnergy Y)
    (hloc : hardSphereIsLocalCollision N r Y)
    (hY0 : Y 0 = Z₀.1) (hV0 : velocityMap Y 0 = Z₀.2) :
    Y = orderedWeylTrajectory N r Z₀ := by
  let W₀ : ConfigSpace N × ConfigSpace N := (shiftMap N (-(2 * r)) Z₀.1, Z₀.2)
  have hW₀ : W₀ ∈ goodInitialData N := mem_orderedGoodInitialData_iff.mp hZ₀
  let Y₀ : ℝ → ConfigSpace N := fun t => shiftMap N (-(2 * r)) (Y t)
  let cShift : ConfigSpace N := (-(2 * r)) • (∑ i : Fin N, ((i : ℝ) + 1) • basisVec N i)
  have hY₀_eq : Y₀ = fun s => Y s + cShift := by
    funext s
    ext k
    simp [Y₀, cShift, shiftMap_apply]
    ring
  have hshift_deriv : ∀ t : ℝ, velocityMap Y₀ t = velocityMap Y t := by
    intro t
    rw [hY₀_eq]
    have hLR := ((orderedIsBilliardTrajectory_def N r Y).mp hY).2.1
    rcases ((isLeftRightDiff_def Y).mp hLR t).1 with ⟨vL, hvL⟩
    have hvL_eq : velocityMap Y t = vL := velocityMap_eq_of_hasDerivWithinAt hvL
    have hvL' : HasDerivWithinAt (fun s => Y s + cShift) vL (Set.Iic t) t := by
      simpa using hvL.add_const cShift
    rw [hvL_eq, velocityMap_eq_of_hasDerivWithinAt hvL']
  have hY₀_traj : IsBilliardTrajectory N Y₀ := by
    rw [orderedIsBilliardTrajectory_def] at hY
    rw [isBilliardTrajectory_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨hcont, S, hlocS⟩ := (isPiecewiseAffine_def Y).mp hY.1
      rw [isPiecewiseAffine_def]
      refine ⟨(continuous_shiftMap N _).comp hcont, S, fun t ht => ?_⟩
      obtain ⟨ε, hε, x₀, v₀, haff⟩ := hlocS t ht
      refine ⟨ε, hε, shiftMap N (-(2 * r)) x₀, v₀, fun s hs => ?_⟩
      ext k
      simp [Y₀, haff s hs, shiftMap_apply]
      ring
    · rw [isLeftRightDiff_def]
      intro t
      rw [hY₀_eq]
      rcases ((isLeftRightDiff_def Y).mp hY.2.1 t) with ⟨⟨vL, hvL⟩, ⟨vR, hvR⟩⟩
      exact ⟨⟨vL, by simpa using hvL.add_const cShift⟩,
        ⟨vR, by simpa using hvR.add_const cShift⟩⟩
    · intro t
      have ht := hY.2.2.1 t
      rw [mem_orderedHardSphereTable_iff] at ht
      rw [mem_fundamentalTable_iff]
      intro i j hij
      have h1 := ht hij
      simp only [Y₀, shiftMap_apply]
      linarith
    · intro τ hnotdiff
      have hnotdiffY : ¬ DifferentiableAt ℝ Y τ := by
        intro hd
        apply hnotdiff
        rw [hY₀_eq]
        exact hd.add_const cShift
      have hbd := hY.2.2.2 τ hnotdiffY
      rw [mem_orderedTableBoundary_iff] at hbd
      rw [mem_tableBoundary_iff]
      refine ⟨?_, fun hint => hbd.2 ?_⟩
      · rw [mem_fundamentalTable_iff]
        intro i j hij
        have h1 := (mem_orderedHardSphereTable_iff.mp hbd.1) hij
        simp only [Y₀, shiftMap_apply]
        linarith
      · rw [interior_fundamentalTable, Set.mem_ofPred_eq] at hint
        have hopen : IsOpen {X : ConfigSpace N | StrictMono (shiftMap N (-(2 * r)) X)} := by
          have heq : {X : ConfigSpace N | StrictMono (shiftMap N (-(2 * r)) X)} =
              ⋂ (i : Fin N) (j : Fin N) (_ : i < j),
                {X : ConfigSpace N |
                  shiftMap N (-(2 * r)) X i < shiftMap N (-(2 * r)) X j} := by
            ext X
            simp only [Set.mem_ofPred_eq, Set.mem_iInter, StrictMono]
          rw [heq]
          refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
            isOpen_iInter_of_finite fun _ => ?_
          exact isOpen_lt
            ((continuous_coord N i).comp (continuous_shiftMap N (-(2 * r))))
            ((continuous_coord N j).comp (continuous_shiftMap N (-(2 * r))))
        refine mem_interior.mpr ⟨{X : ConfigSpace N | StrictMono (shiftMap N (-(2 * r)) X)},
          fun X hX => ?_, hopen, hint⟩
        rw [mem_orderedHardSphereTable_iff]
        intro i j hij
        rcases eq_or_lt_of_le hij with rfl | hlt
        · linarith
        · have h1 := hX hlt
          simp only [shiftMap_apply] at h1
          linarith
  have hY₀_mom : ConservesMomentumAndEnergy Y₀ := by
    rw [conservesMomentumAndEnergy_def] at hmom ⊢
    intro t
    rw [hshift_deriv t, hshift_deriv 0]
    exact hmom t
  have hY₀_loc : IsLocalCollision N Y₀ := by
    rw [isLocalCollision_def]
    intro t k hk
    have hshift_right : rightVelocityMap Y₀ t = rightVelocityMap Y t := by
      rw [hY₀_eq]
      rcases ((isLeftRightDiff_def Y).mp
        ((orderedIsBilliardTrajectory_def N r Y).mp hY).2.1 t).2 with ⟨vR, hvR⟩
      rw [rightVelocityMap_eq_of_hasDerivWithinAt hvR,
        rightVelocityMap_eq_of_hasDerivWithinAt (by simpa using hvR.add_const cShift)]
    rw [hshift_right, hshift_deriv]
    rw [hardSphereIsLocalCollision_def] at hloc
    refine hloc t k fun j hjk habs => hk j hjk ?_
    have hord := ((orderedIsBilliardTrajectory_def N r Y).mp hY).2.2.1 t
    rw [mem_orderedHardSphereTable_iff] at hord
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hle := hord (le_of_lt hlt)
      have hpos : 0 < Y t k - Y t j := by
        have hj_lt : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast (hlt : j.1 + 1 ≤ k.1)
        nlinarith
      rw [abs_sub_comm, abs_of_pos hpos] at habs
      have hj_lt : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast (hlt : j.1 + 1 ≤ k.1)
      have hj_eq_k : (j.1 : ℝ) + 1 = (k.1 : ℝ) := by nlinarith
      simp only [Y₀, shiftMap_apply]
      nlinarith
    · have hle := hord (le_of_lt hgt)
      have hpos : 0 < Y t j - Y t k := by
        have hk_lt : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast (hgt : k.1 + 1 ≤ j.1)
        nlinarith
      rw [abs_of_pos hpos] at habs
      have hk_lt : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast (hgt : k.1 + 1 ≤ j.1)
      have hk_eq_j : (k.1 : ℝ) + 1 = (j.1 : ℝ) := by nlinarith
      simp only [Y₀, shiftMap_apply]
      nlinarith
  have heq0 : Y₀ = weylTrajectory N W₀ :=
    billiardTrajectory_eq_weylTrajectory hW₀ hY₀_traj hY₀_mom hY₀_loc
      (by simp [Y₀, W₀, hY0]) (by rw [hshift_deriv, hV0])
  funext t
  have ht := congrFun heq0 t
  dsimp only [Y₀] at ht
  rw [orderedWeylTrajectory, ← ht, shiftMap_add_neg_self]

/-- Existence and uniqueness on $\mathcal{Q}_r$: for $r > 0$ and $Z_0 \in \mathcal{G}_r$, there
exists a unique momentum- and energy-conserving contact-local billiard trajectory on $\mathcal{Q}_r$
matching $Z_0$ at $t = 0$, given by `orderedWeylTrajectory N r Z₀`. -/
theorem orderedBilliardTrajectory_existsUnique {N : ℕ} {r : ℝ} (hr : 0 < r)
    {Z₀ : ConfigSpace N × ConfigSpace N} (hZ₀ : Z₀ ∈ orderedGoodInitialData N r) :
    ∃! Y : ℝ → ConfigSpace N,
      orderedIsBilliardTrajectory N r Y ∧ ConservesMomentumAndEnergy Y ∧
        hardSphereIsLocalCollision N r Y ∧ Y 0 = Z₀.1 ∧ velocityMap Y 0 = Z₀.2 := by
  refine ⟨orderedWeylTrajectory N r Z₀,
    ⟨orderedWeylTrajectory_isBilliardTrajectory hZ₀,
      orderedWeylTrajectory_conservesMomentumAndEnergy hZ₀,
      orderedWeylTrajectory_isLocalCollision hr hZ₀,
      (orderedWeylTrajectory_initial hZ₀).1,
      (orderedWeylTrajectory_initial hZ₀).2⟩,
    fun Y hY => orderedBilliardTrajectory_unique hr hZ₀ hY.1 hY.2.1 hY.2.2.1
      hY.2.2.2.1 hY.2.2.2.2⟩

/-- Full-table Weyl-group representation trajectory on $\mathcal{P}_r$. -/
noncomputable def hardSphereWeylTrajectory (N : ℕ) (r : ℝ)
    (Z₀ : ConfigSpace N × ConfigSpace N) (t : ℝ) : ConfigSpace N :=
  ∑ π : Equiv.Perm (Fin N),
    Set.indicator
      ((fun W : ConfigSpace N × ConfigSpace N =>
        (permAction π (shiftMap N (2 * r) W.1), permAction π W.2)) '' tableTangentBundle N)
      (fun _ => permAction π (shiftMap N (2 * r)
        (weylTrajectory N
          (shiftMap N (-(2 * r)) (permAction π.symm Z₀.1), permAction π.symm Z₀.2) t)))
      Z₀

/-- On the $\pi$-component of $T\mathcal{P}_r$ (for $r > 0$), `hardSphereWeylTrajectory N r Z₀`
reduces to the conjugated Weyl trajectory. -/
theorem hardSphereWeylTrajectory_eq_of_mem {N : ℕ} {r : ℝ} (hr : 0 < r)
    {π : Equiv.Perm (Fin N)} {W₀ : ConfigSpace N × ConfigSpace N}
    (hW₀ : W₀ ∈ tableTangentBundle N) (t : ℝ) :
    hardSphereWeylTrajectory N r
        (permAction π (shiftMap N (2 * r) W₀.1), permAction π W₀.2) t =
      permAction π (shiftMap N (2 * r) (weylTrajectory N W₀ t)) := by
  let Z₀ := (permAction π (shiftMap N (2 * r) W₀.1), permAction π W₀.2)
  have hmemπ : Z₀ ∈ (fun W : ConfigSpace N × ConfigSpace N =>
      (permAction π (shiftMap N (2 * r) W.1), permAction π W.2)) '' tableTangentBundle N :=
    ⟨W₀, hW₀, rfl⟩
  rw [hardSphereWeylTrajectory, Finset.sum_eq_single π]
  · simp [hmemπ, Z₀]
  · intro σ _ hne
    have hnot : Z₀ ∉ (fun W : ConfigSpace N × ConfigSpace N =>
        (permAction σ (shiftMap N (2 * r) W.1), permAction σ W.2)) '' tableTangentBundle N := by
      rintro ⟨W₁, hW₁, hEq⟩
      have hX : permAction σ (shiftMap N (2 * r) W₁.1) = permAction π (shiftMap N (2 * r) W₀.1) :=
        congrArg Prod.fst hEq
      have hdisj := pairwiseDisjoint_perm_shift_fundamentalTable hr hne
      have hx1 : permAction σ (shiftMap N (2 * r) W₁.1) ∈
          (permAction σ ∘ shiftMap N (2 * r)) '' fundamentalTable N :=
        ⟨W₁.1, (mem_tableTangentBundle_iff.mp hW₁).1, rfl⟩
      have hx0 : permAction π (shiftMap N (2 * r) W₀.1) ∈
          (permAction π ∘ shiftMap N (2 * r)) '' fundamentalTable N :=
        ⟨W₀.1, (mem_tableTangentBundle_iff.mp hW₀).1, rfl⟩
      rw [hX] at hx1
      exact Set.disjoint_left.mp hdisj hx1 hx0
    rw [Set.indicator_of_notMem hnot]
  · intro hm; exact absurd (Finset.mem_univ π) hm

/-- Double-sum Weyl-group representation formula on $\mathcal{P}_r$ off the collision times. -/
theorem hardSphereWeylTrajectory_eq_sum_of_notMem {N : ℕ} {r : ℝ} (hr : 0 < r)
    {π : Equiv.Perm (Fin N)} {W₀ : ConfigSpace N × ConfigSpace N}
    (hW₀ : W₀ ∈ goodInitialData N) {t : ℝ} (ht : t ∉ discontinuitySet N W₀) :
    let Z₀ := (permAction π (shiftMap N (2 * r) W₀.1), permAction π W₀.2)
    hardSphereWeylTrajectory N r Z₀ t =
      ∑ σ : Equiv.Perm (Fin N), ∑ g : weylGroupA N,
        Set.indicator
          ((fun W : ConfigSpace N × ConfigSpace N =>
            (permAction σ (shiftMap N (2 * r) W.1), permAction σ W.2)) '' tableTangentBundle N)
          (fun _ => Set.indicator ((weylAction N g).symm '' fundamentalChamber N)
            (fun _ => permAction σ (shiftMap N (2 * r)
              (weylAction N g (shiftMap N (-(2 * r)) (permAction σ.symm Z₀.1) +
                t • permAction σ.symm Z₀.2))))
            (shiftMap N (-(2 * r)) (permAction σ.symm Z₀.1) + t • permAction σ.symm Z₀.2))
          Z₀ := by
  intro Z₀
  have hT := goodInitialData_subset_tableTangentBundle N hW₀
  rw [hardSphereWeylTrajectory_eq_of_mem hr hT t, weylTrajectory_eq_raw_of_notMem ht,
    weylRawTrajectory_def]
  have hmemπ : Z₀ ∈ (fun W : ConfigSpace N × ConfigSpace N =>
      (permAction π (shiftMap N (2 * r) W.1), permAction π W.2)) '' tableTangentBundle N :=
    ⟨W₀, hT, rfl⟩
  rw [Finset.sum_eq_single π]
  · simp only [hmemπ, Set.indicator_of_mem]
    have hZ₀_simp : shiftMap N (-(2 * r)) (permAction π.symm Z₀.1) +
        t • permAction π.symm Z₀.2 = W₀.1 + t • W₀.2 := by
      simp [Z₀]
    rw [hZ₀_simp]
    by_cases hex : ∃ g : weylGroupA N,
        W₀.1 + t • W₀.2 ∈ (weylAction N g).symm '' fundamentalChamber N
    · obtain ⟨g, hg⟩ := hex
      have hsum1 :
          (∑ c : weylGroupA N,
            Set.indicator ((weylAction N c).symm '' fundamentalChamber N) (weylAction N c)
              (W₀.1 + t • W₀.2)) =
            weylAction N g (W₀.1 + t • W₀.2) := by
        refine (Finset.sum_eq_single_of_mem g (Finset.mem_univ g) fun h _ hne => ?_).trans
          (Set.indicator_of_mem hg _)
        have hnot : W₀.1 + t • W₀.2 ∉ (weylAction N h).symm '' fundamentalChamber N :=
          Set.disjoint_left.mp (pairwiseDisjoint_weylChambers N hne.symm) hg
        exact Set.indicator_of_notMem hnot _
      have hsum2 :
          (∑ c : weylGroupA N,
            Set.indicator ((weylAction N c).symm '' fundamentalChamber N)
              (fun _ => permAction π (shiftMap N (2 * r)
                (weylAction N c (W₀.1 + t • W₀.2))))
              (W₀.1 + t • W₀.2)) =
            permAction π (shiftMap N (2 * r) (weylAction N g (W₀.1 + t • W₀.2))) := by
        refine (Finset.sum_eq_single_of_mem g (Finset.mem_univ g) fun h _ hne => ?_).trans
          (Set.indicator_of_mem hg _)
        have hnot : W₀.1 + t • W₀.2 ∉ (weylAction N h).symm '' fundamentalChamber N :=
          Set.disjoint_left.mp (pairwiseDisjoint_weylChambers N hne.symm) hg
        exact Set.indicator_of_notMem hnot _
      rw [hsum1, hsum2, map_add, map_smul]
    · push Not at hex
      exfalso
      have ht' : W₀.1 + t • W₀.2 ∉ hyperplanePencil N := by
        simpa [discontinuitySet_def] using ht
      obtain ⟨g, hg, _⟩ := existsUnique_weyl_chamber ht'
      exact hex g hg
  · intro σ _ hne
    have hnot : Z₀ ∉ (fun W : ConfigSpace N × ConfigSpace N =>
        (permAction σ (shiftMap N (2 * r) W.1), permAction σ W.2)) '' tableTangentBundle N := by
      rintro ⟨W₁, hW₁, hEq⟩
      have hX : permAction σ (shiftMap N (2 * r) W₁.1) = permAction π (shiftMap N (2 * r) W₀.1) :=
        congrArg Prod.fst hEq
      have hdisj := pairwiseDisjoint_perm_shift_fundamentalTable hr hne
      have hx1 : permAction σ (shiftMap N (2 * r) W₁.1) ∈
          (permAction σ ∘ shiftMap N (2 * r)) '' fundamentalTable N :=
        ⟨W₁.1, (mem_tableTangentBundle_iff.mp hW₁).1, rfl⟩
      have hx0 : permAction π (shiftMap N (2 * r) W₀.1) ∈
          (permAction π ∘ shiftMap N (2 * r)) '' fundamentalTable N :=
        ⟨W₀.1, (mem_tableTangentBundle_iff.mp hT).1, rfl⟩
      rw [hX] at hx1
      exact Set.disjoint_left.mp hdisj hx1 hx0
    simp only [hnot, not_false_eq_true, Set.indicator_of_notMem, Finset.sum_const_zero]
  · intro hm; exact absurd (Finset.mem_univ π) hm

private theorem perm_shift_eq_weylAction_add {N : ℕ} (r : ℝ) (π : Equiv.Perm (Fin N))
    (X : ℝ → ConfigSpace N) :
    (fun s => permAction π (shiftMap N (2 * r) (X s))) =
      fun s => weylAction N (permMulEquivWeylGroupA N π)
        (X s + (2 * r) • (∑ i : Fin N, ((i : ℝ) + 1) • basisVec N i)) := by
  funext s
  rw [weylAction_perm]
  congr 1
  ext k
  simp [shiftMap_apply]
  ring

/-- Left velocity of a shifted and permuted trajectory $\pi(S_{2r}(X(t)))$ equals
$\pi(\mathrm{velocityMap}\;X\;t)$. -/
theorem perm_shift_velocityMap {N : ℕ} (r : ℝ) (π : Equiv.Perm (Fin N))
    {X : ℝ → ConfigSpace N} (hLR : IsLeftRightDiff X) (t : ℝ) :
    velocityMap (fun s => permAction π (shiftMap N (2 * r) (X s))) t =
      permAction π (velocityMap X t) := by
  let gπ := weylAction N (permMulEquivWeylGroupA N π)
  let cShift : ConfigSpace N := (2 * r) • (∑ i : Fin N, ((i : ℝ) + 1) • basisVec N i)
  rcases ((isLeftRightDiff_def X).mp hLR t).1 with ⟨vL, hvL⟩
  have hvL_eq : velocityMap X t = vL := velocityMap_eq_of_hasDerivWithinAt hvL
  have hvL2 : HasDerivWithinAt (fun s => permAction π (shiftMap N (2 * r) (X s)))
      (gπ vL) (Set.Iic t) t := by
    rw [perm_shift_eq_weylAction_add r π X]
    exact HasFDerivAt.comp_hasDerivWithinAt t gπ.toContinuousLinearMap.hasFDerivAt
      (by simpa [cShift] using hvL.add_const cShift)
  rw [velocityMap_eq_of_hasDerivWithinAt hvL2, hvL_eq, weylAction_perm]

/-- Right velocity of a shifted and permuted trajectory $\pi(S_{2r}(X(t)))$ equals
$\pi(\mathrm{rightVelocityMap}\;X\;t)$. -/
theorem perm_shift_rightVelocityMap {N : ℕ} (r : ℝ) (π : Equiv.Perm (Fin N))
    {X : ℝ → ConfigSpace N} (hLR : IsLeftRightDiff X) (t : ℝ) :
    rightVelocityMap (fun s => permAction π (shiftMap N (2 * r) (X s))) t =
      permAction π (rightVelocityMap X t) := by
  let gπ := weylAction N (permMulEquivWeylGroupA N π)
  let cShift : ConfigSpace N := (2 * r) • (∑ i : Fin N, ((i : ℝ) + 1) • basisVec N i)
  rcases ((isLeftRightDiff_def X).mp hLR t).2 with ⟨vR, hvR⟩
  have hvR_eq : rightVelocityMap X t = vR := rightVelocityMap_eq_of_hasDerivWithinAt hvR
  have hvR2 : HasDerivWithinAt (fun s => permAction π (shiftMap N (2 * r) (X s)))
      (gπ vR) (Set.Ici t) t := by
    rw [perm_shift_eq_weylAction_add r π X]
    exact HasFDerivAt.comp_hasDerivWithinAt t gπ.toContinuousLinearMap.hasFDerivAt
      (by simpa [cShift] using hvR.add_const cShift)
  rw [rightVelocityMap_eq_of_hasDerivWithinAt hvR2, hvR_eq, weylAction_perm]

/-- For $r > 0$, transporting a billiard trajectory $X$ on $\mathcal{Q}$ via $\pi \circ S_{2r}$
yields a hard-sphere billiard trajectory on $\mathcal{P}_r$. -/
theorem perm_shift_isBilliardTrajectory {N : ℕ} {r : ℝ} (hr : 0 < r)
    (π : Equiv.Perm (Fin N)) {X : ℝ → ConfigSpace N} (hX : IsBilliardTrajectory N X) :
    hardSphereIsBilliardTrajectory N r (fun s => permAction π (shiftMap N (2 * r) (X s))) := by
  rw [isBilliardTrajectory_def] at hX
  rw [hardSphereIsBilliardTrajectory_def]
  let gπ := weylAction N (permMulEquivWeylGroupA N π)
  let cShift : ConfigSpace N := (2 * r) • (∑ i : Fin N, ((i : ℝ) + 1) • basisVec N i)
  have hlin : (fun s => permAction π (shiftMap N (2 * r) (X s))) = fun s => gπ (X s + cShift) :=
    perm_shift_eq_weylAction_add r π X
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨hcont, S, hlocS⟩ := (isPiecewiseAffine_def X).mp hX.1
    rw [isPiecewiseAffine_def]
    refine ⟨(continuous_permAction π).comp ((continuous_shiftMap N (2 * r)).comp hcont),
      S, fun t ht => ?_⟩
    obtain ⟨ε, hε, x₀, v₀, haff⟩ := hlocS t ht
    refine ⟨ε, hε, permAction π (shiftMap N (2 * r) x₀), permAction π v₀, fun s hs => ?_⟩
    have hsEq : shiftMap N (2 * r) (X s) = shiftMap N (2 * r) x₀ + s • v₀ := by
      ext k
      simp [haff s hs, shiftMap_apply]
      ring
    rw [hsEq, ← weylAction_perm π, ← weylAction_perm π, ← weylAction_perm π,
      map_add, map_smul]
  · rw [isLeftRightDiff_def, hlin]
    intro t
    rcases ((isLeftRightDiff_def X).mp hX.2.1 t) with ⟨⟨vL, hvL⟩, ⟨vR, hvR⟩⟩
    exact ⟨⟨gπ vL, HasFDerivAt.comp_hasDerivWithinAt t gπ.toContinuousLinearMap.hasFDerivAt
        (by simpa using hvL.add_const cShift)⟩,
      ⟨gπ vR, HasFDerivAt.comp_hasDerivWithinAt t gπ.toContinuousLinearMap.hasFDerivAt
        (by simpa using hvR.add_const cShift)⟩⟩
  · intro t
    rw [hardSphereTable_eq_iUnion_perm (le_of_lt hr), Set.mem_iUnion]
    exact ⟨π, X t, hX.2.2.1 t, rfl⟩
  · intro τ hnotdiff
    have hnotdiffX : ¬ DifferentiableAt ℝ X τ := by
      intro hd
      apply hnotdiff
      rw [hlin]
      exact gπ.toContinuousLinearMap.differentiableAt.comp τ
        (hd.add (differentiableAt_const cShift))
    have hbd := hX.2.2.2 τ hnotdiffX
    obtain ⟨hQ, i, hi, heqi⟩ := mem_tableBoundary_iff_exists_adj.mp hbd
    rw [mem_hardSphereBoundary_iff]
    refine ⟨?_, π i, π ⟨i.1 + 1, hi⟩,
      π.injective.ne (Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self i.1))), ?_⟩
    · rw [hardSphereTable_eq_iUnion_perm (le_of_lt hr), Set.mem_iUnion]
      exact ⟨π, X τ, hQ, rfl⟩
    · simp only [permAction_apply, Equiv.symm_apply_apply, shiftMap_apply, heqi]
      have hdiff : X τ ⟨i.1 + 1, hi⟩ + ((i : ℕ) + 1 : ℝ) * (2 * r) -
          (X τ ⟨i.1 + 1, hi⟩ + ((i.1 + 1 : ℕ) + 1 : ℝ) * (2 * r)) = -(2 * r) := by
        push_cast; ring
      rw [hdiff, abs_neg, abs_of_pos (by linarith)]

/-- Transporting a momentum- and energy-conserving trajectory on $\mathcal{Q}$ via
$\pi \circ S_{2r}$ preserves momentum and kinetic energy conservation. -/
theorem perm_shift_conservesMomentumAndEnergy {N : ℕ} (r : ℝ) (π : Equiv.Perm (Fin N))
    {X : ℝ → ConfigSpace N} (hLR : IsLeftRightDiff X) (hmom : ConservesMomentumAndEnergy X) :
    ConservesMomentumAndEnergy (fun s => permAction π (shiftMap N (2 * r) (X s))) := by
  let gπ : ConfigSpace N ≃ₗᵢ[ℝ] ConfigSpace N := weylAction N (permMulEquivWeylGroupA N π)
  have hgπ_eq : ∀ Y : ConfigSpace N, permAction π Y = gπ Y := fun Y => by
    simp [gπ, weylAction_perm]
  rw [conservesMomentumAndEnergy_def] at hmom ⊢
  intro t
  rw [perm_shift_velocityMap r π hLR t, perm_shift_velocityMap r π hLR 0]
  refine ⟨?_, ?_⟩
  · rw [inner_onesVec_eq_sum, inner_onesVec_eq_sum]
    simp only [permAction_apply]
    rw [Equiv.sum_comp π.symm (fun k => velocityMap X t k),
      Equiv.sum_comp π.symm (fun k => velocityMap X 0 k)]
    have h1 := (hmom t).1
    rw [inner_onesVec_eq_sum, inner_onesVec_eq_sum] at h1
    exact h1
  · rw [hgπ_eq, hgπ_eq, gπ.norm_map, gπ.norm_map]
    exact (hmom t).2

/-- For $r > 0$, transporting a contact-local billiard trajectory $X$ on $\mathcal{Q}$ via
$\pi \circ S_{2r}$ yields a contact-local hard-sphere trajectory on $\mathcal{P}_r$. -/
theorem perm_shift_isLocalCollision {N : ℕ} {r : ℝ} (hr : 0 < r) (π : Equiv.Perm (Fin N))
    {X : ℝ → ConfigSpace N} (hX : IsBilliardTrajectory N X) (hloc : IsLocalCollision N X) :
    hardSphereIsLocalCollision N r (fun s => permAction π (shiftMap N (2 * r) (X s))) := by
  have hLR := ((isBilliardTrajectory_def N X).mp hX).2.1
  rw [isLocalCollision_def] at hloc
  rw [hardSphereIsLocalCollision_def]
  intro t k hk
  rw [perm_shift_rightVelocityMap r π hLR t, perm_shift_velocityMap r π hLR t,
    permAction_apply, permAction_apply]
  refine hloc t (π.symm k) fun j hjk heq => ?_
  have hmon := mem_fundamentalTable_iff.mp (((isBilliardTrajectory_def N X).mp hX).2.2.1 t)
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · let m : Fin N := ⟨(π.symm k).1 - 1, by omega⟩
    have hm1 : m.1 + 1 = (π.symm k).1 := by simp [m]; omega
    have hmk_ne : m ≠ π.symm k := Fin.ne_of_lt (Fin.lt_def.mpr (by simp [m]; omega))
    have hmeq : X t m = X t (π.symm k) := by
      have hjm : j ≤ m := Fin.le_def.mpr (by simp [m]; omega)
      have hmk : m ≤ π.symm k := Fin.le_def.mpr (by simp [m])
      exact le_antisymm (hmon hmk) (heq ▸ hmon hjm)
    apply hk (π m) (fun h => hmk_ne (by simpa using congrArg π.symm h))
    simp only [permAction_apply, Equiv.symm_apply_apply, shiftMap_apply, hmeq]
    have hm1_r : ((m : ℕ) + 1 : ℝ) = (π.symm k : ℕ) := by exact_mod_cast hm1
    have hdiff : X t (π.symm k) + ((m : ℕ) + 1 : ℝ) * (2 * r) -
        (X t (π.symm k) + ((π.symm k : ℕ) + 1 : ℝ) * (2 * r)) = -(2 * r) := by
      rw [← hm1_r]; ring
    rw [hdiff, abs_neg, abs_of_pos (by linarith)]
  · let m : Fin N := ⟨(π.symm k).1 + 1, by omega⟩
    have hk1 : (π.symm k).1 + 1 = m.1 := rfl
    have hmk_ne : m ≠ π.symm k := Fin.ne_of_gt (Fin.lt_def.mpr (by simp [m]))
    have hmeq : X t m = X t (π.symm k) := by
      have hkm : π.symm k ≤ m := Fin.le_def.mpr (by simp [m])
      have hmj : m ≤ j := Fin.le_def.mpr (by simp [m]; omega)
      exact le_antisymm ((hmon hmj).trans_eq heq) (hmon hkm)
    apply hk (π m) (fun h => hmk_ne (by simpa using congrArg π.symm h))
    simp only [permAction_apply, Equiv.symm_apply_apply, shiftMap_apply, hmeq]
    have hk1_r : ((π.symm k : ℕ) + 1 : ℝ) = (m : ℕ) := by exact_mod_cast hk1
    have hdiff : X t (π.symm k) + ((m : ℕ) + 1 : ℝ) * (2 * r) -
        (X t (π.symm k) + ((π.symm k : ℕ) + 1 : ℝ) * (2 * r)) = 2 * r := by
      rw [← hk1_r]; ring
    rw [hdiff, abs_of_pos (by linarith)]

/-- For $r > 0$, transporting a trajectory $X$ on $\mathcal{Q}$ via $\pi \circ S_{2r}$ preserves
its collision-time set exactly. -/
theorem perm_shift_hardSphereCollisionTimes_eq {N : ℕ} {r : ℝ} (hr : 0 < r)
    (π : Equiv.Perm (Fin N)) {X : ℝ → ConfigSpace N} (hQ : ∀ t, X t ∈ fundamentalTable N) :
    hardSphereCollisionTimes N r (fun s => permAction π (shiftMap N (2 * r) (X s))) =
      collisionTimes N X := by
  ext t
  rw [mem_hardSphereCollisionTimes_iff, mem_collisionTimes_iff, mem_hardSphereBoundary_iff,
    mem_tableBoundary_iff]
  have hQt := hQ t
  have hPr : permAction π (shiftMap N (2 * r) (X t)) ∈ hardSphereTable N r := by
    rw [hardSphereTable_eq_iUnion_perm (le_of_lt hr), Set.mem_iUnion]
    exact ⟨π, X t, hQt, rfl⟩
  constructor
  · rintro ⟨_, a, b, hab, hdist⟩
    refine ⟨hQt, fun hint => ?_⟩
    rw [interior_fundamentalTable, Set.mem_ofPred_eq] at hint
    have hst : StrictMono (X t) := hint
    simp only [permAction_apply, shiftMap_apply] at hdist
    have hne : π.symm a ≠ π.symm b := π.symm.injective.ne hab
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt_v : X t (π.symm a) < X t (π.symm b) := hst hlt
      have hab_r : ((π.symm a : ℕ) + 1 : ℝ) ≤ (π.symm b : ℕ) := by
        exact_mod_cast (hlt : (π.symm a).1 + 1 ≤ (π.symm b).1)
      have hneg : X t (π.symm a) + ((π.symm a : ℕ) + 1 : ℝ) * (2 * r) -
          (X t (π.symm b) + ((π.symm b : ℕ) + 1 : ℝ) * (2 * r)) < -(2 * r) := by nlinarith
      rw [abs_of_neg (by linarith)] at hdist
      linarith
    · have hgt_v : X t (π.symm b) < X t (π.symm a) := hst hgt
      have hba_r : ((π.symm b : ℕ) + 1 : ℝ) ≤ (π.symm a : ℕ) := by
        exact_mod_cast (hgt : (π.symm b).1 + 1 ≤ (π.symm a).1)
      have hpos : 2 * r < X t (π.symm a) + ((π.symm a : ℕ) + 1 : ℝ) * (2 * r) -
          (X t (π.symm b) + ((π.symm b : ℕ) + 1 : ℝ) * (2 * r)) := by nlinarith
      rw [abs_of_pos (by linarith)] at hdist
      linarith
  · rintro ⟨_, hnot_int⟩
    refine ⟨hPr, ?_⟩
    obtain ⟨_, i, hi, heqi⟩ := mem_tableBoundary_iff_exists_adj.mp
      (mem_tableBoundary_iff.mpr ⟨hQt, hnot_int⟩)
    refine ⟨π i, π ⟨i.1 + 1, hi⟩,
      π.injective.ne (Fin.ne_of_lt (Fin.lt_def.mpr (Nat.lt_succ_self i.1))), ?_⟩
    simp only [permAction_apply, Equiv.symm_apply_apply, shiftMap_apply, heqi]
    have hdiff : X t ⟨i.1 + 1, hi⟩ + ((i : ℕ) + 1 : ℝ) * (2 * r) -
        (X t ⟨i.1 + 1, hi⟩ + ((i.1 + 1 : ℕ) + 1 : ℝ) * (2 * r)) = -(2 * r) := by
      push_cast; ring
    rw [hdiff, abs_neg, abs_of_pos (by linarith)]

private theorem hardSphereWeylTrajectory_fun_eq_of_mem {N : ℕ} {r : ℝ} (hr : 0 < r)
    {π : Equiv.Perm (Fin N)} {W₀ : ConfigSpace N × ConfigSpace N}
    (hW₀ : W₀ ∈ goodInitialData N) :
    hardSphereWeylTrajectory N r
        (permAction π (shiftMap N (2 * r) W₀.1), permAction π W₀.2) =
      fun s => permAction π (shiftMap N (2 * r) (weylTrajectory N W₀ s)) :=
  funext fun s =>
    hardSphereWeylTrajectory_eq_of_mem hr (goodInitialData_subset_tableTangentBundle N hW₀) s

/-- For $r > 0$ and $Z_0 \in \mathcal{G}_{\mathcal{P}_r}$, `hardSphereWeylTrajectory N r Z₀` is a
billiard trajectory on $\mathcal{P}_r$. -/
theorem hardSphereWeylTrajectory_isBilliardTrajectory {N : ℕ} {r : ℝ} (hr : 0 < r)
    {Z₀ : ConfigSpace N × ConfigSpace N} (hZ₀ : Z₀ ∈ hardSphereGoodInitialData N r) :
    hardSphereIsBilliardTrajectory N r (hardSphereWeylTrajectory N r Z₀) := by
  rcases mem_hardSphereGoodInitialData_iff.mp hZ₀ with ⟨π, W₀, hW₀, rfl⟩
  rw [hardSphereWeylTrajectory_fun_eq_of_mem hr hW₀]
  exact perm_shift_isBilliardTrajectory hr π (weylTrajectory_isBilliardTrajectory hW₀)

/-- For $r > 0$ and $Z_0 \in \mathcal{G}_{\mathcal{P}_r}$, `hardSphereWeylTrajectory N r Z₀`
conserves total linear momentum and kinetic energy. -/
theorem hardSphereWeylTrajectory_conservesMomentumAndEnergy {N : ℕ} {r : ℝ} (hr : 0 < r)
    {Z₀ : ConfigSpace N × ConfigSpace N} (hZ₀ : Z₀ ∈ hardSphereGoodInitialData N r) :
    ConservesMomentumAndEnergy (hardSphereWeylTrajectory N r Z₀) := by
  rcases mem_hardSphereGoodInitialData_iff.mp hZ₀ with ⟨π, W₀, hW₀, rfl⟩
  rw [hardSphereWeylTrajectory_fun_eq_of_mem hr hW₀]
  exact perm_shift_conservesMomentumAndEnergy r π
    ((isBilliardTrajectory_def N _).mp (weylTrajectory_isBilliardTrajectory hW₀)).2.1
    (weylTrajectory_conservesMomentumAndEnergy hW₀)

/-- For $r > 0$ and $Z_0 \in \mathcal{G}_{\mathcal{P}_r}$, `hardSphereWeylTrajectory N r Z₀`
satisfies contact locality. -/
theorem hardSphereWeylTrajectory_isLocalCollision {N : ℕ} {r : ℝ} (hr : 0 < r)
    {Z₀ : ConfigSpace N × ConfigSpace N} (hZ₀ : Z₀ ∈ hardSphereGoodInitialData N r) :
    hardSphereIsLocalCollision N r (hardSphereWeylTrajectory N r Z₀) := by
  rcases mem_hardSphereGoodInitialData_iff.mp hZ₀ with ⟨π, W₀, hW₀, rfl⟩
  rw [hardSphereWeylTrajectory_fun_eq_of_mem hr hW₀]
  exact perm_shift_isLocalCollision hr π (weylTrajectory_isBilliardTrajectory hW₀)
    (weylTrajectory_isLocalCollision hW₀)

/-- For $r > 0$ and $Z_0 \in \mathcal{G}_{\mathcal{P}_r}$, `hardSphereWeylTrajectory N r Z₀`
matches the initial datum $(Z_0.1, Z_0.2)$ at $t = 0$. -/
theorem hardSphereWeylTrajectory_initial {N : ℕ} {r : ℝ} (hr : 0 < r)
    {Z₀ : ConfigSpace N × ConfigSpace N} (hZ₀ : Z₀ ∈ hardSphereGoodInitialData N r) :
    hardSphereWeylTrajectory N r Z₀ 0 = Z₀.1 ∧
      velocityMap (hardSphereWeylTrajectory N r Z₀) 0 = Z₀.2 := by
  rcases mem_hardSphereGoodInitialData_iff.mp hZ₀ with ⟨π, W₀, hW₀, rfl⟩
  have hLR := ((isBilliardTrajectory_def N _).mp (weylTrajectory_isBilliardTrajectory hW₀)).2.1
  have hinit := weylTrajectory_initial hW₀
  rw [hardSphereWeylTrajectory_fun_eq_of_mem hr hW₀]
  exact ⟨by simp [hinit.1], by rw [perm_shift_velocityMap r π hLR 0, hinit.2]⟩

/-- For $r > 0$ and a good initial datum on the $\pi$-component of $T\mathcal{P}_r$, the
hard-sphere collision times of `hardSphereWeylTrajectory` coincide with the finite set
`discontinuitySet N W₀`. -/
theorem hardSphereCollisionTimes_weylTrajectory_eq {N : ℕ} {r : ℝ} (hr : 0 < r)
    {π : Equiv.Perm (Fin N)} {W₀ : ConfigSpace N × ConfigSpace N}
    (hW₀ : W₀ ∈ goodInitialData N) :
    let Z₀ := (permAction π (shiftMap N (2 * r) W₀.1), permAction π W₀.2)
    hardSphereCollisionTimes N r (hardSphereWeylTrajectory N r Z₀) = discontinuitySet N W₀ ∧
      (hardSphereCollisionTimes N r (hardSphereWeylTrajectory N r Z₀)).Finite := by
  intro Z₀
  have heq : hardSphereCollisionTimes N r (hardSphereWeylTrajectory N r Z₀) =
      discontinuitySet N W₀ := by
    rw [hardSphereWeylTrajectory_fun_eq_of_mem hr hW₀,
      perm_shift_hardSphereCollisionTimes_eq hr π
        ((isBilliardTrajectory_def N _).mp (weylTrajectory_isBilliardTrajectory hW₀)).2.2.1,
      collisionTimes_weylTrajectory_eq hW₀]
  exact ⟨heq, heq ▸ finite_discontinuitySet_of_mem_goodInitialData hW₀⟩

private theorem strictMono_eq_of_perm {N : ℕ} {f : Fin N → ℝ}
    {π σ : Equiv.Perm (Fin N)}
    (hπ : StrictMono (fun k => f (π k))) (hσ : StrictMono (fun k => f (σ k))) :
    σ = π := by
  ext j
  let ψ : Equiv.Perm (Fin N) := π.trans σ.symm
  have hψ : ∀ k : Fin N, f (π k) = f (σ (ψ k)) := fun k => by
    simp [ψ, Equiv.trans_apply]
  have hcard : ∀ k : Fin N,
      (Finset.univ.filter (fun m : Fin N => f (π m) < f (π k))).card = k.1 := by
    intro k
    have heq : Finset.univ.filter (fun m : Fin N => f (π m) < f (π k)) = Finset.Iio k := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      exact ⟨fun hlt => by by_contra hle; exact not_lt_of_ge (hπ.monotone (not_lt.mp hle)) hlt,
        fun hlt => hπ hlt⟩
    rw [heq, Fin.card_Iio]
  have hcard' : ∀ k : Fin N,
      (Finset.univ.filter (fun m : Fin N => f (σ m) < f (σ (ψ k)))).card = (ψ k).1 := by
    intro k
    have heq : Finset.univ.filter (fun m : Fin N => f (σ m) < f (σ (ψ k))) = Finset.Iio (ψ k) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      exact ⟨fun hlt => by by_contra hle; exact not_lt_of_ge (hσ.monotone (not_lt.mp hle)) hlt,
        fun hlt => hσ hlt⟩
    rw [heq, Fin.card_Iio]
  have hbij : (Finset.univ.filter (fun m : Fin N => f (π m) < f (π j))).card =
      (Finset.univ.filter (fun m : Fin N => f (σ m) < f (σ (ψ j)))).card := by
    refine Finset.card_bij (fun m _ => ψ m) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      rw [← hψ m, ← hψ j]
      exact hm
    · intro m₁ _ m₂ _ h
      exact ψ.injective h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨ψ.symm b, ?_, Equiv.apply_symm_apply ψ b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hψ (ψ.symm b), hψ j, Equiv.apply_symm_apply ψ b]
      exact hb
  have hψj : ψ j = j := Fin.ext (by rw [← hcard' j, ← hbij, hcard j])
  have h1 : σ (ψ j) = π j := by simp [ψ, Equiv.trans_apply]
  rw [hψj] at h1
  exact congrArg Fin.val h1

private theorem hardSphereTrajectory_stays_in_component {N : ℕ} {r : ℝ} (hr : 0 < r)
    {π : Equiv.Perm (Fin N)} {Y : ℝ → ConfigSpace N}
    (hY : hardSphereIsBilliardTrajectory N r Y)
    (hY0 : Y 0 ∈ (permAction π ∘ shiftMap N (2 * r)) '' fundamentalTable N) (t : ℝ) :
    Y t ∈ (permAction π ∘ shiftMap N (2 * r)) '' fundamentalTable N := by
  rcases hY0 with ⟨X₀, hX₀, hY0_eq⟩
  have hYcont : Continuous Y :=
    ((isPiecewiseAffine_def Y).mp ((hardSphereIsBilliardTrajectory_def N r Y).mp hY).1).1
  have hYt_tbl : Y t ∈ hardSphereTable N r :=
    ((hardSphereIsBilliardTrajectory_def N r Y).mp hY).2.2.1 t
  rw [hardSphereTable_eq_iUnion_perm (le_of_lt hr), Set.mem_iUnion] at hYt_tbl
  rcases hYt_tbl with ⟨σ, Xt, hXt, hYt_eq⟩
  have hX₀_mon : Monotone X₀ := mem_fundamentalTable_iff.mp hX₀
  have hXt_mon : Monotone Xt := mem_fundamentalTable_iff.mp hXt
  have hπ_strict : StrictMono (fun k => Y t (π k)) := by
    intro j k hjk
    have hjk_ne : π j ≠ π k := π.injective.ne (ne_of_lt hjk)
    let f : ℝ → ℝ := fun s => Y s (π k) - Y s (π j)
    have hf_cont : Continuous f :=
      ((continuous_coord N (π k)).comp hYcont).sub ((continuous_coord N (π j)).comp hYcont)
    have hf_ne : ∀ s : ℝ, f s ≠ 0 := by
      intro s hfs
      have hs_tbl := ((hardSphereIsBilliardTrajectory_def N r Y).mp hY).2.2.1 s
      have hgap := (mem_hardSphereTable_iff.mp hs_tbl) (π k) (π j) hjk_ne.symm
      have hdiff0 : Y s (π k) - Y s (π j) = 0 := hfs
      rw [hdiff0, abs_zero] at hgap
      linarith
    have hf0_pos : 0 < f 0 := by
      dsimp [f]
      rw [← hY0_eq]
      simp only [Function.comp_apply, permAction_apply, shiftMap_apply, Equiv.symm_apply_apply]
      have hle := hX₀_mon (le_of_lt hjk)
      have hj_lt : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast (hjk : j.1 + 1 ≤ k.1)
      nlinarith
    have hft_pos : 0 < f t := by
      rcases lt_or_gt_of_ne (hf_ne t) with hneg | hpos
      · exfalso
        have hconn : IsPreconnected (f '' Set.univ) :=
          isPreconnected_univ.image f hf_cont.continuousOn
        have hzero : (0 : ℝ) ∈ Set.Icc (f t) (f 0) := ⟨le_of_lt hneg, le_of_lt hf0_pos⟩
        obtain ⟨s, _, hfs⟩ := hconn.Icc_subset
          ⟨t, Set.mem_univ t, rfl⟩ ⟨0, Set.mem_univ 0, rfl⟩ hzero
        exact hf_ne s hfs
      · exact hpos
    dsimp [f] at hft_pos
    linarith
  have hσ_strict : StrictMono (fun k => Y t (σ k)) := by
    intro j k hjk
    rw [← hYt_eq]
    simp only [permAction_apply, shiftMap_apply, Equiv.symm_apply_apply]
    have hle := hXt_mon (le_of_lt hjk)
    have hj_lt : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast (hjk : j.1 + 1 ≤ k.1)
    nlinarith
  have hσ : σ = π := strictMono_eq_of_perm hπ_strict hσ_strict
  subst hσ
  exact ⟨Xt, hXt, hYt_eq⟩

/-- For $r > 0$ and $Z_0 \in \mathcal{G}_{\mathcal{P}_r}$, `hardSphereWeylTrajectory N r Z₀` is
the unique momentum- and energy-conserving contact-local billiard trajectory on $\mathcal{P}_r$
matching $Z_0$. -/
theorem hardSphereBilliardTrajectory_unique {N : ℕ} {r : ℝ} (hr : 0 < r)
    {Z₀ : ConfigSpace N × ConfigSpace N} (hZ₀ : Z₀ ∈ hardSphereGoodInitialData N r)
    {Y : ℝ → ConfigSpace N}
    (hY : hardSphereIsBilliardTrajectory N r Y) (hmom : ConservesMomentumAndEnergy Y)
    (hloc : hardSphereIsLocalCollision N r Y)
    (hY0 : Y 0 = Z₀.1) (hV0 : velocityMap Y 0 = Z₀.2) :
    Y = hardSphereWeylTrajectory N r Z₀ := by
  rw [mem_hardSphereGoodInitialData_iff] at hZ₀
  rcases hZ₀ with ⟨π, W₀, hW₀, hZ₀_eq⟩
  have hX₀ : Z₀.1 = permAction π (shiftMap N (2 * r) W₀.1) := congrArg Prod.fst hZ₀_eq.symm
  have hV₀ : Z₀.2 = permAction π W₀.2 := congrArg Prod.snd hZ₀_eq.symm
  let gπ : ConfigSpace N ≃ₗᵢ[ℝ] ConfigSpace N := weylAction N (permMulEquivWeylGroupA N π.symm)
  have hgπ_eq : ∀ X : ConfigSpace N, permAction π.symm X = gπ X := fun X => by
    simp [gπ, weylAction_perm]
  let Yord : ℝ → ConfigSpace N := fun t => permAction π.symm (Y t)
  have hYord_gπ : Yord = fun t => gπ (Y t) := funext fun t => hgπ_eq (Y t)
  have hYord_in : ∀ t : ℝ, Yord t ∈ orderedHardSphereTable N r := by
    intro t
    have hcomp := hardSphereTrajectory_stays_in_component hr hY (π := π)
      ⟨W₀.1, (mem_tableTangentBundle_iff.mp
        (goodInitialData_subset_tableTangentBundle N hW₀)).1, by simp [hY0, hX₀]⟩ t
    rcases hcomp with ⟨Xt, hXt, hYt_eq⟩
    have h1 : Yord t = shiftMap N (2 * r) Xt := by
      dsimp only [Yord]
      rw [← hYt_eq]
      ext k
      simp
    rw [h1, mem_orderedHardSphereTable_iff]
    intro i j hij
    have hle := (mem_fundamentalTable_iff.mp hXt) hij
    simp only [shiftMap_apply]
    linarith
  have hperm_deriv : ∀ t : ℝ, velocityMap Yord t = permAction π.symm (velocityMap Y t) := by
    intro t
    rw [hYord_gπ, hgπ_eq]
    have hLR := ((hardSphereIsBilliardTrajectory_def N r Y).mp hY).2.1
    rcases ((isLeftRightDiff_def Y).mp hLR t).1 with ⟨vL, hvL⟩
    have hvL_eq : velocityMap Y t = vL := velocityMap_eq_of_hasDerivWithinAt hvL
    have hvL' : HasDerivWithinAt (fun s => gπ (Y s)) (gπ vL) (Set.Iic t) t :=
      HasFDerivAt.comp_hasDerivWithinAt t gπ.toContinuousLinearMap.hasFDerivAt hvL
    rw [hvL_eq, velocityMap_eq_of_hasDerivWithinAt hvL']
  have hperm_right_deriv : ∀ t : ℝ,
      rightVelocityMap Yord t = permAction π.symm (rightVelocityMap Y t) := by
    intro t
    rw [hYord_gπ, hgπ_eq]
    have hLR := ((hardSphereIsBilliardTrajectory_def N r Y).mp hY).2.1
    rcases ((isLeftRightDiff_def Y).mp hLR t).2 with ⟨vR, hvR⟩
    have hvR_eq : rightVelocityMap Y t = vR := rightVelocityMap_eq_of_hasDerivWithinAt hvR
    have hvR' : HasDerivWithinAt (fun s => gπ (Y s)) (gπ vR) (Set.Ici t) t :=
      HasFDerivAt.comp_hasDerivWithinAt t gπ.toContinuousLinearMap.hasFDerivAt hvR
    rw [hvR_eq, rightVelocityMap_eq_of_hasDerivWithinAt hvR']
  have hYord_traj : orderedIsBilliardTrajectory N r Yord := by
    rw [hardSphereIsBilliardTrajectory_def] at hY
    rw [orderedIsBilliardTrajectory_def]
    refine ⟨?_, ?_, hYord_in, ?_⟩
    · obtain ⟨hcont, S, hlocS⟩ := (isPiecewiseAffine_def Y).mp hY.1
      rw [isPiecewiseAffine_def]
      refine ⟨(continuous_permAction π.symm).comp hcont, S, fun t ht => ?_⟩
      obtain ⟨ε, hε, x₀, v₀, haff⟩ := hlocS t ht
      refine ⟨ε, hε, permAction π.symm x₀, permAction π.symm v₀, fun s hs => ?_⟩
      dsimp only [Yord]
      rw [haff s hs, hgπ_eq, hgπ_eq, hgπ_eq, map_add, map_smul]
    · rw [isLeftRightDiff_def]
      intro t
      rw [hYord_gπ]
      rcases ((isLeftRightDiff_def Y).mp hY.2.1 t) with ⟨⟨vL, hvL⟩, ⟨vR, hvR⟩⟩
      exact ⟨⟨gπ vL, HasFDerivAt.comp_hasDerivWithinAt t gπ.toContinuousLinearMap.hasFDerivAt hvL⟩,
        ⟨gπ vR, HasFDerivAt.comp_hasDerivWithinAt t gπ.toContinuousLinearMap.hasFDerivAt hvR⟩⟩
    · intro τ hnotdiff
      have hnotdiffY : ¬ DifferentiableAt ℝ Y τ := by
        intro hd
        apply hnotdiff
        rw [hYord_gπ]
        exact gπ.toContinuousLinearMap.differentiableAt.comp τ hd
      have hbd := hY.2.2.2 τ hnotdiffY
      rw [mem_hardSphereBoundary_iff] at hbd
      rw [mem_orderedTableBoundary_iff]
      refine ⟨hYord_in τ, fun hint => ?_⟩
      rcases hbd.2 with ⟨a, b, hab, heq2r⟩
      have hsub : orderedHardSphereTable N r ⊆
          {X : ConfigSpace N | ∀ i j : Fin N, i ≠ j → 2 * r ≤ |X i - X j|} := by
        intro X hX i j hij
        have hord := mem_orderedHardSphereTable_iff.mp hX
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hle := hord (le_of_lt hlt)
          have hi_lt : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast (hlt : i.1 + 1 ≤ j.1)
          rw [abs_of_neg (by nlinarith)]
          nlinarith
        · have hle := hord (le_of_lt hgt)
          have hj_lt : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast (hgt : j.1 + 1 ≤ i.1)
          rw [abs_of_pos (by nlinarith)]
          nlinarith
      have hstrict_gap : ∀ i j : Fin N, i ≠ j → 2 * r < |Yord τ i - Yord τ j| := by
        obtain ⟨U, hUsub, hUopen, hτU⟩ := mem_interior.mp hint
        intro i j hij
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUopen (Yord τ) hτU
        let δ' : ℝ := min (δ / 2) r
        have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) hr
        have hδ'_le_r : δ' ≤ r := min_le_right _ _
        let d : ConfigSpace N := (δ' / 2) • (basisVec N i - basisVec N j)
        have hd_norm : ‖d‖ < δ := by
          have hb_sq : ∀ m : Fin N, ‖basisVec N m‖ ^ 2 ≤ 1 := fun m => by
            rw [PiLp.norm_sq_eq_of_L2]
            have hsum : (∑ k : Fin N, ‖basisVec N m k‖ ^ 2) = 1 := by
              rw [Finset.sum_eq_single m]
              · simp
              · intro k _ hkm; simp [hkm]
              · intro hm; exact absurd (Finset.mem_univ m) hm
            linarith
          have hb1 : ‖basisVec N i‖ ≤ 1 := by nlinarith [hb_sq i, norm_nonneg (basisVec N i)]
          have hb2 : ‖basisVec N j‖ ≤ 1 := by nlinarith [hb_sq j, norm_nonneg (basisVec N j)]
          have hsub_le : ‖basisVec N i - basisVec N j‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by linarith)
          have hpos : 0 < δ' / 2 := half_pos hδ'_pos
          have hδ'_le : δ' ≤ δ / 2 := min_le_left _ _
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hpos)]
          nlinarith
        have h1 : Yord τ + d ∈ orderedHardSphereTable N r := hUsub (hball (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          exact hd_norm))
        have h2 : Yord τ - d ∈ orderedHardSphereTable N r := hUsub (hball (by
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact hd_norm))
        have hg1 := hsub h1 i j hij
        have hg2 := hsub h2 i j hij
        have hd_coord : d i - d j = δ' := by
          simp only [d, PiLp.smul_apply, PiLp.sub_apply, basisVec_apply,
            smul_eq_mul, hij, hij.symm, ↓reduceIte]
          ring
        have hc1 : (Yord τ + d) i - (Yord τ + d) j = (Yord τ i - Yord τ j) + δ' := by
          simp only [PiLp.add_apply]; linarith
        have hc2 : (Yord τ - d) i - (Yord τ - d) j = (Yord τ i - Yord τ j) - δ' := by
          simp only [PiLp.sub_apply]; linarith
        rw [hc1] at hg1
        rw [hc2] at hg2
        by_cases hsign : 0 ≤ Yord τ i - Yord τ j
        · rw [abs_of_nonneg hsign]
          by_contra hle2r
          push Not at hle2r
          have hnonneg2 : 0 ≤ (Yord τ i - Yord τ j) - δ' := by
            have hge2r := hsub (hYord_in τ) i j hij
            rw [abs_of_nonneg hsign] at hge2r
            linarith
          rw [abs_of_nonneg hnonneg2] at hg2
          linarith
        · push Not at hsign
          rw [abs_of_neg hsign]
          by_contra hle2r
          push Not at hle2r
          have hneg1 : (Yord τ i - Yord τ j) + δ' < 0 := by
            have hge2r := hsub (hYord_in τ) i j hij
            rw [abs_of_neg hsign] at hge2r
            linarith
          rw [abs_of_neg hneg1] at hg1
          linarith
      have hgap_ab := hstrict_gap (π.symm a) (π.symm b) (π.symm.injective.ne hab)
      simp only [Yord, permAction_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at hgap_ab
      linarith
  have hYord_mom : ConservesMomentumAndEnergy Yord := by
    rw [conservesMomentumAndEnergy_def] at hmom ⊢
    intro t
    rw [hperm_deriv t, hperm_deriv 0]
    refine ⟨?_, ?_⟩
    · rw [inner_onesVec_eq_sum, inner_onesVec_eq_sum]
      simp only [permAction_apply, Equiv.symm_symm]
      rw [Equiv.sum_comp π (fun k => velocityMap Y t k),
        Equiv.sum_comp π (fun k => velocityMap Y 0 k)]
      have h1 := (hmom t).1
      rw [inner_onesVec_eq_sum, inner_onesVec_eq_sum] at h1
      exact h1
    · rw [hgπ_eq, hgπ_eq, gπ.norm_map, gπ.norm_map]
      exact (hmom t).2
  have hYord_loc : hardSphereIsLocalCollision N r Yord := by
    rw [hardSphereIsLocalCollision_def] at hloc ⊢
    intro t k hk
    rw [hperm_right_deriv, hperm_deriv]
    simp only [permAction_apply, Equiv.symm_symm]
    refine hloc t (π k) fun j hjk habs => hk (π.symm j) (fun h => hjk (by
      calc
        j = π (π.symm j) := (Equiv.apply_symm_apply π j).symm
        _ = π k := congrArg π h)) ?_
    simpa [Yord, permAction_apply, Equiv.symm_symm, Equiv.apply_symm_apply] using habs
  have hord_good : (shiftMap N (2 * r) W₀.1, W₀.2) ∈ orderedGoodInitialData N r :=
    mem_orderedGoodInitialData_iff.mpr (by simpa [shiftMap_neg_add_self] using hW₀)
  have heq_ord := orderedBilliardTrajectory_unique hr hord_good hYord_traj hYord_mom hYord_loc
    (by ext k; simp [Yord, hY0, hX₀])
    (by rw [hperm_deriv, hV0, hV₀]; ext k; simp)
  have hT := goodInitialData_subset_tableTangentBundle N hW₀
  funext t
  have ht := congrFun heq_ord t
  dsimp only [Yord] at ht
  rw [orderedWeylTrajectory, shiftMap_neg_add_self] at ht
  rw [← hZ₀_eq, hardSphereWeylTrajectory_eq_of_mem hr hT t]
  have h1 : permAction π (permAction π.symm (Y t)) =
      permAction π (shiftMap N (2 * r) (weylTrajectory N W₀ t)) := congrArg (permAction π) ht
  simpa using h1

/-- Existence and uniqueness on $\mathcal{P}_r$: for $r > 0$ and
$Z_0 \in \mathcal{G}_{\mathcal{P}_r}$, there exists a unique momentum- and energy-conserving
contact-local billiard trajectory on $\mathcal{P}_r$ matching $Z_0$ at $t = 0$, given by
`hardSphereWeylTrajectory N r Z₀`. -/
theorem hardSphereBilliardTrajectory_existsUnique {N : ℕ} {r : ℝ} (hr : 0 < r)
    {Z₀ : ConfigSpace N × ConfigSpace N} (hZ₀ : Z₀ ∈ hardSphereGoodInitialData N r) :
    ∃! Y : ℝ → ConfigSpace N,
      hardSphereIsBilliardTrajectory N r Y ∧ ConservesMomentumAndEnergy Y ∧
        hardSphereIsLocalCollision N r Y ∧ Y 0 = Z₀.1 ∧ velocityMap Y 0 = Z₀.2 := by
  refine ⟨hardSphereWeylTrajectory N r Z₀,
    ⟨hardSphereWeylTrajectory_isBilliardTrajectory hr hZ₀,
      hardSphereWeylTrajectory_conservesMomentumAndEnergy hr hZ₀,
      hardSphereWeylTrajectory_isLocalCollision hr hZ₀,
      (hardSphereWeylTrajectory_initial hr hZ₀).1,
      (hardSphereWeylTrajectory_initial hr hZ₀).2⟩,
    fun Y hY => hardSphereBilliardTrajectory_unique hr hZ₀ hY.1 hY.2.1 hY.2.2.1
      hY.2.2.2.1 hY.2.2.2.2⟩

end

end Papers.arxiv_2311_00446
