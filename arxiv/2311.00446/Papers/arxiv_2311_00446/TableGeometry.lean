module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Wilkinson, "Weyl Group Representation
   of Billiard Trajectories for One-dimensional Hard Sphere Dynamics", arXiv:2311.00446 (v1),
   https://arxiv.org/abs/2311.00446. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Hard Sphere Billiard Table and Fundamental Table (`arXiv:2311.00446v1`)

Formalizes Section 2.1 of Mark Wilkinson's preprint
*Weyl Group Representation of Billiard Trajectories for One-dimensional Hard Sphere Dynamics*
(`arXiv:2311.00446v1`).

## Main declarations

* `ConfigSpace`, `onesVec`, `basisVec`: the ambient $N$-dimensional Euclidean configuration
  space $\mathbb{R}^N$, the all-ones vector $\mathbf{1}$, and canonical basis vectors $e_i^N$.
* `hardSphereTable`, `orderedHardSphereTable`, `fundamentalTable`, `tableBoundary`, `shiftMap`,
  `permAction`: the hard sphere billiard table $\mathcal{P}_r$, ordered component
  $\mathcal{Q}_r$, fundamental table $\mathcal{Q}$, boundary $\partial\mathcal{Q}$, shift map
  $S_r$, and coordinate permutation action $\pi \cdot X$.
* `hardSphereTable_eq_iUnion_perm`: repaired decomposition
  $\mathcal{P}_r = \bigcup_{\pi \in \mathfrak{s}(N)} (\pi \circ S_{2r})\mathcal{Q}$ for $r \ge 0$.
* `isClosed_fundamentalTable`, `interior_fundamentalTable`, `tableBoundary_eq_frontier`,
  `mem_tableBoundary_iff_exists_adj`: topological properties of $\mathcal{Q}$ and
  $\partial\mathcal{Q}$.

## Source correspondence

* Section 2.1, Eqs. (9)--(13): `hardSphereTable`, `orderedHardSphereTable`,
  `fundamentalTable`, `shiftMap`, `hardSphereTable_eq_iUnion_perm`.

## Formalization Notes

* In Section 2.1, $\mathcal{Q}_r$ enforces $x_i - 2ir \le x_{i+1} - 2(i+1)r$ (adjacent spacing
  $2r$), whereas $S_r(X) = X + r \sum_{i=1}^N i e_i^N$ shifts by $ir$ rather than $2ir$, and the
  component decomposition writes $(S_r \circ \pi)\mathcal{Q}$ instead of
  $(\pi \circ S_{2r})\mathcal{Q}$.
  Using $(\pi \circ S_{2r})\mathcal{Q}$ restores $S_{2r}(\mathcal{Q}) = \mathcal{Q}_r$ and
  $\mathcal{P}_r = \bigcup_{\pi \in \mathfrak{s}(N)} (\pi \circ S_{2r})\mathcal{Q}$.
  See `Papers/arxiv_2311_00446/Errata.lean` and `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2311_00446

public section

/-- Ambient $N$-dimensional Euclidean configuration space $\mathbb{R}^N$. -/
abbrev ConfigSpace (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- The vector $\mathbf{1} = \sum_{i=1}^N e_i^N \in \mathbb{R}^N$ of all ones. -/
noncomputable def onesVec (N : ℕ) : ConfigSpace N :=
  WithLp.toLp 2 (fun _ => (1 : ℝ))

/-- The $i$-th canonical basis vector $e_i^N \in \mathbb{R}^N$. -/
noncomputable def basisVec (N : ℕ) (i : Fin N) : ConfigSpace N :=
  EuclideanSpace.single i 1

@[simp]
theorem onesVec_apply (N : ℕ) (i : Fin N) : onesVec N i = 1 := by
  rfl

@[simp]
theorem basisVec_apply (N : ℕ) (i j : Fin N) :
    basisVec N i j = if j = i then 1 else 0 := by
  simp [basisVec, PiLp.single_apply]

/-- Inner product with $e_i^N$ extracts the $i$-th coordinate. -/
@[simp]
theorem inner_basisVec_right {N : ℕ} (Y : ConfigSpace N) (i : Fin N) :
    inner ℝ Y (basisVec N i) = Y i := by
  simp [basisVec, EuclideanSpace.inner_single_right]

/-- Inner product with $\mathbf{1}$ is the sum of coordinates. -/
theorem inner_onesVec_eq_sum {N : ℕ} (V : ConfigSpace N) :
    inner ℝ V (onesVec N) = ∑ i : Fin N, V i := by
  simp [PiLp.inner_apply, onesVec]

/-- The hard sphere billiard table $\mathcal{P}_r \subset \mathbb{R}^N$ of spheres of radius $r$. -/
def hardSphereTable (N : ℕ) (r : ℝ) : Set (ConfigSpace N) :=
  {X : ConfigSpace N | ∀ i j : Fin N, i ≠ j → 2 * r ≤ |X i - X j|}

@[simp]
theorem mem_hardSphereTable_iff {N : ℕ} {r : ℝ} {X : ConfigSpace N} :
    X ∈ hardSphereTable N r ↔ ∀ i j : Fin N, i ≠ j → 2 * r ≤ |X i - X j| := by
  rfl

/-- The connected component $\mathcal{Q}_r \subset \mathcal{P}_r$ of ordered configurations
$x_1 - 2r \le x_2 - 4r \le \dots \le x_N - 2Nr$. -/
def orderedHardSphereTable (N : ℕ) (r : ℝ) : Set (ConfigSpace N) :=
  {X : ConfigSpace N | Monotone fun i : Fin N => X i - 2 * ((i : ℕ) + 1 : ℝ) * r}

@[simp]
theorem mem_orderedHardSphereTable_iff {N : ℕ} {r : ℝ} {X : ConfigSpace N} :
    X ∈ orderedHardSphereTable N r ↔
      Monotone fun i : Fin N => X i - 2 * ((i : ℕ) + 1 : ℝ) * r := by
  rfl

/-- The fundamental table $\mathcal{Q} = \{X \in \mathbb{R}^N : x_1 \le \dots \le x_N\}$. -/
def fundamentalTable (N : ℕ) : Set (ConfigSpace N) :=
  {X : ConfigSpace N | Monotone X}

@[simp]
theorem mem_fundamentalTable_iff {N : ℕ} {X : ConfigSpace N} :
    X ∈ fundamentalTable N ↔ Monotone X := by
  rfl

/-- The topological boundary $\partial\mathcal{Q} := \mathcal{Q} \setminus \mathcal{Q}^\circ$. -/
def tableBoundary (N : ℕ) : Set (ConfigSpace N) :=
  fundamentalTable N \ interior (fundamentalTable N)

theorem tableBoundary_def (N : ℕ) :
    tableBoundary N = fundamentalTable N \ interior (fundamentalTable N) := by
  rfl

@[simp]
theorem mem_tableBoundary_iff {N : ℕ} {X : ConfigSpace N} :
    X ∈ tableBoundary N ↔ X ∈ fundamentalTable N ∧ X ∉ interior (fundamentalTable N) := by
  rfl

theorem tableBoundary_subset_fundamentalTable (N : ℕ) :
    tableBoundary N ⊆ fundamentalTable N := by
  intro _ hX
  exact (mem_tableBoundary_iff.mp hX).1

/-- The shift map $S_r(X) := X + r \sum_{i=1}^N i e_i^N$ (with 1-based coordinate weights). -/
noncomputable def shiftMap (N : ℕ) (r : ℝ) (X : ConfigSpace N) : ConfigSpace N :=
  WithLp.toLp 2 (fun i : Fin N => X i + ((i : ℕ) + 1 : ℝ) * r)

@[simp]
theorem shiftMap_apply (N : ℕ) (r : ℝ) (X : ConfigSpace N) (i : Fin N) :
    shiftMap N r X i = X i + ((i : ℕ) + 1 : ℝ) * r := by
  rfl

theorem shiftMap_neg_add_self (N : ℕ) (r : ℝ) (X : ConfigSpace N) :
    shiftMap N (-r) (shiftMap N r X) = X := by
  ext i
  simp only [shiftMap_apply]
  linarith

theorem shiftMap_add_neg_self (N : ℕ) (r : ℝ) (X : ConfigSpace N) :
    shiftMap N r (shiftMap N (-r) X) = X := by
  ext i
  simp only [shiftMap_apply]
  linarith

@[simp]
theorem shiftMap_add (N : ℕ) (r₁ r₂ : ℝ) (X : ConfigSpace N) :
    shiftMap N r₁ (shiftMap N r₂ X) = shiftMap N (r₁ + r₂) X := by
  ext i
  simp only [shiftMap_apply]
  ring

@[simp]
theorem shiftMap_zero (N : ℕ) (X : ConfigSpace N) :
    shiftMap N 0 X = X := by
  ext i
  simp

/-- Permutation action $(\pi \cdot X)_i = X_{\pi^{-1}(i)}$ on $\mathbb{R}^N$. -/
noncomputable def permAction {N : ℕ} (π : Equiv.Perm (Fin N)) (X : ConfigSpace N) :
    ConfigSpace N :=
  WithLp.toLp 2 (fun i : Fin N => X (π.symm i))

@[simp]
theorem permAction_apply {N : ℕ} (π : Equiv.Perm (Fin N)) (X : ConfigSpace N) (i : Fin N) :
    permAction π X i = X (π.symm i) := by
  rfl

@[simp]
theorem permAction_one {N : ℕ} (X : ConfigSpace N) : permAction 1 X = X := by
  ext i
  rfl

@[simp]
theorem permAction_mul {N : ℕ} (π₁ π₂ : Equiv.Perm (Fin N)) (X : ConfigSpace N) :
    permAction (π₁ * π₂) X = permAction π₁ (permAction π₂ X) := by
  ext i
  simp [Equiv.Perm.mul_def]

@[simp]
theorem permAction_symm_apply {N : ℕ} (π : Equiv.Perm (Fin N)) (X : ConfigSpace N) :
    permAction π.symm (permAction π X) = X := by
  ext i
  simp

@[simp]
theorem permAction_apply_symm {N : ℕ} (π : Equiv.Perm (Fin N)) (X : ConfigSpace N) :
    permAction π (permAction π.symm X) = X := by
  ext i
  simp

/-- Equivalence between $S_{2r}(X) \in \mathcal{Q}_r$ and $X \in \mathcal{Q}$. -/
theorem shiftMap_two_mul_mem_orderedHardSphereTable_iff {N : ℕ} {r : ℝ} (X : ConfigSpace N) :
    shiftMap N (2 * r) X ∈ orderedHardSphereTable N r ↔ X ∈ fundamentalTable N := by
  simp only [mem_orderedHardSphereTable_iff, mem_fundamentalTable_iff, shiftMap_apply, Monotone]
  constructor
  · intro h i j hij
    have h1 := h hij
    linarith
  · intro h i j hij
    have h1 := h hij
    linarith

/-- The image of $\mathcal{Q}$ under $S_{2r}$ is $\mathcal{Q}_r$. -/
theorem shiftMap_two_mul_image_fundamentalTable (N : ℕ) (r : ℝ) :
    shiftMap N (2 * r) '' fundamentalTable N = orderedHardSphereTable N r := by
  ext Y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact (shiftMap_two_mul_mem_orderedHardSphereTable_iff X).2 hX
  · intro hY
    refine ⟨shiftMap N (-(2 * r)) Y, ?_, shiftMap_add_neg_self N (2 * r) Y⟩
    rw [← shiftMap_two_mul_mem_orderedHardSphereTable_iff (r := r), shiftMap_add_neg_self]
    exact hY

/-- Membership in $\mathcal{Q}_r$ implies membership in $\mathcal{P}_r$ when $r \ge 0$. -/
theorem orderedHardSphereTable_subset_hardSphereTable {N : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    orderedHardSphereTable N r ⊆ hardSphereTable N r := by
  intro X hX i j hij
  rw [mem_orderedHardSphereTable_iff] at hX
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hmon := hX (le_of_lt hlt)
    have hnat : ((i : ℕ) + 1 : ℝ) ≤ (j : ℕ) := by
      exact_mod_cast (hlt : (i : ℕ) + 1 ≤ (j : ℕ))
    have hnonneg : 0 ≤ X j - X i := by nlinarith
    rw [abs_sub_comm, abs_of_nonneg hnonneg]
    nlinarith
  · have hmon := hX (le_of_lt hgt)
    have hnat : ((j : ℕ) + 1 : ℝ) ≤ (i : ℕ) := by
      exact_mod_cast (hgt : (j : ℕ) + 1 ≤ (i : ℕ))
    have hnonneg : 0 ≤ X i - X j := by nlinarith
    rw [abs_of_nonneg hnonneg]
    nlinarith

/-- Repaired decomposition
$\mathcal{P}_r = \bigcup_{\pi \in \mathfrak{s}(N)} (\pi \circ S_{2r})\mathcal{Q}$
for any $r \ge 0$. -/
theorem hardSphereTable_eq_iUnion_perm {N : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    hardSphereTable N r =
      ⋃ π : Equiv.Perm (Fin N),
        (fun X => permAction π (shiftMap N (2 * r) X)) '' fundamentalTable N := by
  ext X
  simp only [mem_hardSphereTable_iff, Set.mem_iUnion, Set.mem_image]
  constructor
  · intro hX
    let σ : Equiv.Perm (Fin N) := Tuple.sort (X : Fin N → ℝ)
    refine ⟨σ, shiftMap N (-(2 * r)) (permAction σ.symm X), ?_, ?_⟩
    · intro i j hij
      let f : Fin N → ℝ := fun k =>
        X (σ k) + ((k : ℕ) + 1 : ℝ) * -(2 * r)
      have hstep : ∀ k : Fin N, ∀ hk : k.1 + 1 < N,
          f k ≤ f ⟨k.1 + 1, hk⟩ := by
        intro k hk
        let k' : Fin N := ⟨k.1 + 1, hk⟩
        have hlt : k < k' := Nat.lt_succ_self k.1
        have hsort : X (σ k) ≤ X (σ k') := Tuple.monotone_sort (X : Fin N → ℝ) (le_of_lt hlt)
        have hne : σ k ≠ σ k' := σ.injective.ne (ne_of_lt hlt)
        have hgap : 2 * r ≤ |X (σ k) - X (σ k')| := hX (σ k) (σ k') hne
        have hdiff : 2 * r ≤ X (σ k') - X (σ k) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsort)] at hgap
          exact hgap
        have hk' : ((k' : ℕ) : ℝ) = (k : ℝ) + 1 := by
          simp [k']
        change X (σ k) + ((k : ℕ) + 1 : ℝ) * -(2 * r) ≤
          X (σ k') + ((k' : ℕ) + 1 : ℝ) * -(2 * r)
        rw [hk']
        linarith
      have hind : ∀ d : ℕ, ∀ i j : Fin N, (j : ℕ) = (i : ℕ) + d → f i ≤ f j := by
        intro d
        induction d with
        | zero =>
          intro a b hab
          have : a = b := Fin.ext (by omega)
          subst this
          exact le_rfl
        | succ d ih =>
          intro a b hab
          have hb : b.1 < N := b.2
          have hlt : a.1 + d < N := by omega
          let m : Fin N := ⟨a.1 + d, hlt⟩
          have hm : f a ≤ f m := ih a m rfl
          have hm1 : m.1 + 1 < N := by simp only [m]; omega
          have hmb : b = ⟨m.1 + 1, hm1⟩ := Fin.ext (by simp [m, hab, Nat.add_assoc])
          rw [hmb]
          exact hm.trans (hstep m hm1)
      exact hind (j.1 - i.1) i j (by omega)
    · ext i
      simp only [permAction_apply, shiftMap_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      ring
  · rintro ⟨π, Y, hY, rfl⟩ i j hij
    simp only [permAction_apply, shiftMap_apply]
    have hne : π.symm i ≠ π.symm j := π.symm.injective.ne hij
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmon : Y (π.symm i) ≤ Y (π.symm j) := hY (le_of_lt hlt)
      have h1 : ((π.symm i : ℕ) + 1 : ℝ) ≤ (π.symm j : ℕ) := by
        exact_mod_cast (hlt : (π.symm i : ℕ) + 1 ≤ (π.symm j : ℕ))
      have hnonneg :
          0 ≤ (Y (π.symm j) + ((π.symm j : ℕ) + 1 : ℝ) * (2 * r)) -
            (Y (π.symm i) + ((π.symm i : ℕ) + 1 : ℝ) * (2 * r)) := by nlinarith
      rw [abs_sub_comm, abs_of_nonneg hnonneg]
      nlinarith
    · have hmon : Y (π.symm j) ≤ Y (π.symm i) := hY (le_of_lt hgt)
      have h1 : ((π.symm j : ℕ) + 1 : ℝ) ≤ (π.symm i : ℕ) := by
        exact_mod_cast (hgt : (π.symm j : ℕ) + 1 ≤ (π.symm i : ℕ))
      have hnonneg :
          0 ≤ (Y (π.symm i) + ((π.symm i : ℕ) + 1 : ℝ) * (2 * r)) -
            (Y (π.symm j) + ((π.symm j : ℕ) + 1 : ℝ) * (2 * r)) := by nlinarith
      rw [abs_of_nonneg hnonneg]
      nlinarith

/-- Coordinate evaluation on $\mathbb{R}^N$ is continuous. -/
theorem continuous_coord (N : ℕ) (i : Fin N) :
    Continuous (fun X : ConfigSpace N => X i) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

/-- The fundamental table $\mathcal{Q}$ is closed in $\mathbb{R}^N$. -/
theorem isClosed_fundamentalTable (N : ℕ) : IsClosed (fundamentalTable N) := by
  have heq : fundamentalTable N =
      ⋂ (i : Fin N) (j : Fin N) (_ : i ≤ j), {X : ConfigSpace N | X i ≤ X j} := by
    ext X
    simp [fundamentalTable, Monotone]
  rw [heq]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  exact isClosed_le (continuous_coord N i) (continuous_coord N j)

/-- The interior $\mathcal{Q}^\circ$ equals the set of strictly increasing vectors. -/
theorem interior_fundamentalTable (N : ℕ) :
    interior (fundamentalTable N) = {X : ConfigSpace N | StrictMono X} := by
  ext X
  constructor
  · intro hX
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hX
    rcases hX with ⟨ε, hε, hball⟩
    intro i j hij
    by_contra hle
    push Not at hle
    let Y : ConfigSpace N := WithLp.toLp 2 fun k =>
      if k = i then X i + ε / 2 else X k
    have hYball : Y ∈ Metric.ball X ε := by
      rw [Metric.mem_ball, PiLp.dist_eq_of_L2]
      have hsum : (∑ k : Fin N, dist (Y k) (X k) ^ 2) = (ε / 2) ^ 2 := by
        calc
          (∑ k : Fin N, dist (Y k) (X k) ^ 2)
            = ∑ k : Fin N, if k = i then (ε / 2) ^ 2 else 0 := by
                refine Finset.sum_congr rfl fun k _ => ?_
                by_cases hki : k = i
                · subst hki
                  simp [Y, abs_of_pos hε]
                · simp [Y, hki]
          _ = (ε / 2) ^ 2 := by simp
      rw [hsum, Real.sqrt_sq (le_of_lt (half_pos hε))]
      exact half_lt_self hε
    have hYmon : Monotone Y := hball hYball
    have hYi_le_Yj := hYmon (le_of_lt hij)
    simp only [Y, ↓reduceIte, ne_of_gt hij] at hYi_le_Yj
    linarith
  · intro hX
    let S : Set (ConfigSpace N) :=
      ⋂ (i : Fin N) (j : Fin N) (_ : i < j), {Y : ConfigSpace N | Y i < Y j}
    have hS_open : IsOpen S := by
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun _ => ?_
      exact isOpen_lt (continuous_coord N i) (continuous_coord N j)
    have hXS : X ∈ S := by
      simp only [S, Set.mem_iInter, Set.mem_ofPred_eq]
      exact fun i j hij => hX hij
    have hS_sub : S ⊆ fundamentalTable N := by
      intro Y hY i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · simp only [S, Set.mem_iInter, Set.mem_ofPred_eq] at hY
        exact le_of_lt (hY i j hlt)
    exact mem_interior.mpr ⟨S, hS_sub, hS_open, hXS⟩

/-- Characterization of $\partial\mathcal{Q}$ as the topological frontier of $\mathcal{Q}$. -/
theorem tableBoundary_eq_frontier (N : ℕ) :
    tableBoundary N = frontier (fundamentalTable N) := by
  rw [tableBoundary_def, frontier, (isClosed_fundamentalTable N).closure_eq]

/-- A vector in $\mathcal{Q}$ lies in $\partial\mathcal{Q}$ iff it has an adjacent equality. -/
theorem mem_tableBoundary_iff_exists_adj {N : ℕ} {X : ConfigSpace N} :
    X ∈ tableBoundary N ↔
      X ∈ fundamentalTable N ∧ ∃ i : Fin N, ∃ hi : i.1 + 1 < N, X i = X ⟨i.1 + 1, hi⟩ := by
  rw [mem_tableBoundary_iff, interior_fundamentalTable, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hX, hns⟩
    refine ⟨hX, ?_⟩
    by_contra hno
    push Not at hno
    apply hns
    intro i j hij
    have hstep : ∀ k : Fin N, ∀ hk : k.1 + 1 < N, X k < X ⟨k.1 + 1, hk⟩ := by
      intro k hk
      exact lt_of_le_of_ne (hX (Nat.le_succ k.1)) (hno k hk)
    have hind : ∀ d : ℕ, ∀ a b : Fin N, (b : ℕ) = (a : ℕ) + d + 1 → X a < X b := by
      intro d
      induction d with
      | zero =>
        intro a b hab
        have hb : b.1 < N := b.2
        have hlt : a.1 + 1 < N := by omega
        have hb' : b = ⟨a.1 + 1, hlt⟩ := Fin.ext (by simp [hab])
        rw [hb']
        exact hstep a hlt
      | succ d ih =>
        intro a b hab
        have hb : b.1 < N := b.2
        have hlt : a.1 + d + 1 < N := by omega
        let m : Fin N := ⟨a.1 + d + 1, hlt⟩
        have hm : X a < X m := ih a m rfl
        have hlt2 : m.1 + 1 < N := by simp [m]; omega
        have hb' : b = ⟨m.1 + 1, hlt2⟩ := Fin.ext (by simp [m, hab, Nat.add_assoc])
        rw [hb']
        exact hm.trans (hstep m hlt2)
    exact hind (j.1 - i.1 - 1) i j (by omega)
  · rintro ⟨hX, i, hi, heq⟩
    refine ⟨hX, fun hst => ?_⟩
    have hlt : i < ⟨i.1 + 1, hi⟩ := Nat.lt_succ_self i.1
    exact ne_of_lt (hst hlt) heq

end

end Papers.arxiv_2311_00446
