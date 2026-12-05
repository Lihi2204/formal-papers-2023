module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián C. Cano, Carlos A. Di Prisco,
   "Topological games in Ramsey spaces", arXiv:2305.09611 (v2),
   https://arxiv.org/abs/2305.09611v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.StrictFinitization

/-!
# Strong Axiomatized Topological Ramsey Spaces and Alternative Abstract Ellentuck Proof

Formalization of Section 4 ("On an alternative proof of the abstract Ellentuck theorem") of
Julián C. Cano and Carlos A. Di Prisco, "Topological games in Ramsey spaces"
(`arXiv:2305.09611v2`,
`Topological_games_in_Ramsey_spaces__final_version_.tex` L540–773),
introducing **strong axiomatized topological Ramsey spaces** (`StrongTopologicalRamseySpace`) and
giving an alternative proof of the abstract Ellentuck theorem under standard Lean axioms on
`Descriptive.TopologicalRamseySpace` and `Descriptive.HasStrictFinitization`:

- Open slices $\langle b, B \rangle_m^A$: `openSlice`, `openSlice_eq_matSet_of_depth_eq`,
  `openSlice_eq_iUnion`, `isOpen_ellentuckTopology_openSlice`.
- Strong axiomatized topological Ramsey space and strong amalgamation **A.3*** (Definition 4.1):
  `StrongTopologicalRamseySpace`, `mkTopologicalRamseySpaceOfStrongAmalg`,
  `strongAmalg_nonempty_iff_infinite_approxImage`, `hasNoIsolatedPoints_of_strong`,
  `instStrongTopologicalRamseySpaceInfSubNat`.
- Accepting sets $\mathcal{S}_b^{\mathcal{Q}}$ and Small Lemma (Lemma 4.2): `acceptingSet`,
  `small_lemma`.
- Abstract Matet Lemma (Lemma 4.3): `abstract_matet_lemma`.
- Abstract Ellentuck Theorem (Propositions 4.4, 4.5 and Corollary 4.6): `abstract_ellentuck_1`,
  `abstract_ellentuck_2`, `abstract_ellentuck_3`, `abstract_ellentuck_3_fin`.
-/

public section

namespace Papers.arxiv_2305_09611

open Descriptive PaperLib.SetTheory.Ramsey PaperLib.SetTheory.Ramsey.TopologicalRamseySpace Set
  TopologicalSpace

universe u v

/-! ### 1. Open Slices -/

section OpenSlice

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

/-- The open slice `⟨b, B⟩_m^A = {X ∈ [b, B] | m < depth A (approx (|b| + 1) X)}`. -/
noncomputable def openSlice (b : AR) (B A : R) (m : ℕ) : Set R :=
  {X : R | X ∈ matSet b B ∧ (m : ℕ∞) < depth A (approx (lengthAR R b + 1) X)}

/-- Definitional unfolding of `openSlice`. -/
theorem openSlice_def (b : AR) (B A : R) (m : ℕ) :
    openSlice b B A m =
      {X : R | X ∈ matSet b B ∧ (m : ℕ∞) < depth A (approx (lengthAR R b + 1) X)} := by rfl

/-- Membership characterization for `openSlice`. -/
@[simp, grind =]
theorem mem_openSlice_iff {b : AR} {B A : R} {m : ℕ} {X : R} :
    X ∈ openSlice b B A m ↔
      X ∈ matSet b B ∧ (m : ℕ∞) < depth A (approx (lengthAR R b + 1) X) := by rfl

/-- Every open slice `⟨b, B⟩_m^A` is contained in `[b, B]`. -/
theorem openSlice_subset_matSet (b : AR) (B A : R) (m : ℕ) :
    openSlice b B A m ⊆ matSet b B := fun _ hX ↦ (mem_openSlice_iff.mp hX).1

/-- Under strict finitization, if `depth A b = m`, then `⟨b, B⟩_m^A = [b, B]`. -/
theorem openSlice_eq_matSet_of_depth_eq [HasStrictFinitization R AR]
    {b : AR} {B A : R} {m : ℕ} (hm : depth A b = (m : ℕ∞)) :
    openSlice b B A m = matSet b B := by
  ext X; refine ⟨fun h ↦ (mem_openSlice_iff.mp h).1, fun hX ↦ mem_openSlice_iff.mpr ⟨hX, ?_⟩⟩
  have hStr : IsStrictInitSegAR R b (approx (lengthAR R b + 1) X) :=
    isStrictInitSegAR_iff_exists_lt.mpr ⟨lengthAR R b, lengthAR R b + 1, X, Nat.lt_succ_self _,
      (mem_matSet_iff_le_and_approx_lengthAR.mp hX).2, rfl⟩
  by_contra hle
  exact (not_lt.mp hle).not_gt (hm ▸ depth_lt_depth_of_isStrictInitSegAR hStr
    (lt_of_le_of_lt (not_lt.mp hle) (ENat.natCast_lt_top m)))

/-- Decomposition `⟨b, B⟩_m^A = ⋃ { [c, B] | c ∈ approxImage (|b| + 1) b B ∧ m < depth A c }`. -/
theorem openSlice_eq_iUnion (b : AR) (B A : R) (m : ℕ) :
    openSlice b B A m =
      ⋃ c ∈ {c : AR | c ∈ approxImage (lengthAR R b + 1) b B ∧ (m : ℕ∞) < depth A c},
        matSet c B := by
  ext X; simp only [mem_openSlice_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  refine ⟨fun ⟨hXB, hlt⟩ ↦ ⟨approx (lengthAR R b + 1) X,
      ⟨mem_approxImage_iff.mpr ⟨X, hXB, rfl⟩, hlt⟩,
      mem_matSet_iff.mpr ⟨(mem_matSet_iff.mp hXB).1, lengthAR R b + 1, rfl⟩⟩,
    fun ⟨c, ⟨hc_img, hc_gt⟩, hXc⟩ ↦ ?_⟩
  obtain ⟨D, hDB, hDc⟩ := mem_approxImage_iff.mp hc_img
  exact ⟨matSet_subset_matSet_of_isInitSegAR (isInitSegAR_iff.mpr ⟨lengthAR R b, lengthAR R b + 1,
      D, Nat.le_succ _, (mem_matSet_iff_le_and_approx_lengthAR.mp hDB).2, hDc⟩) le_rfl hXc,
    ((eq_lengthAR_of_approx_eq hDc).symm ▸ (mem_matSet_iff_le_and_approx_lengthAR.mp hXc).2).symm ▸
      hc_gt⟩

/-- Every open slice `⟨b, B⟩_m^A` is open in `ellentuckTopology R`. -/
theorem isOpen_ellentuckTopology_openSlice (b : AR) (B A : R) (m : ℕ) :
    @IsOpen R (ellentuckTopology R) (openSlice b B A m) := by
  rw [openSlice_eq_iUnion]
  exact @isOpen_biUnion _ _ (ellentuckTopology R) _ _ fun c _ ↦ isOpen_ellentuckTopology_matSet c B

/-- `openSlice b B A m` depends on `A` only through `approx m A`. -/
theorem openSlice_eq_of_approx_eq (b : AR) (B : R) {A₁ A₂ : R} {m : ℕ}
    (h : approx m A₁ = approx m A₂) : openSlice b B A₁ m = openSlice b B A₂ m := by
  ext X; simp only [mem_openSlice_iff, ← not_le, depth_le_iff]
  exact and_congr_right fun _ ↦ not_congr
    ⟨fun ⟨n, hn1, hn2⟩ ↦ ⟨n, hn1, approx_eq_of_approx_eq_of_le h hn1 ▸ hn2⟩,
     fun ⟨n, hn1, hn2⟩ ↦ ⟨n, hn1, (approx_eq_of_approx_eq_of_le h hn1).symm ▸ hn2⟩⟩

/-- Monotonicity of `openSlice b B A m` in `B`. -/
theorem openSlice_mono_right (b : AR) {B' B : R} (A : R) (m : ℕ) (h : B' ≤ B) :
    openSlice b B' A m ⊆ openSlice b B A m := fun _ hX ↦
  let ⟨hXB', hlt⟩ := mem_openSlice_iff.mp hX
  mem_openSlice_iff.mpr ⟨matSet_mono_right b h hXB', hlt⟩

end OpenSlice

/-! ### 2. Strong Axiomatized Topological Ramsey Spaces and Strong Amalgamation -/

section StrongTopologicalRamseySpace

/-- A **strong axiomatized topological Ramsey space** is an axiomatized topological Ramsey space
satisfying the strong amalgamation axioms on open slices. -/
class StrongTopologicalRamseySpace (R : Type u) (AR : outParam (Type v))
    [Preorder R] [TopologicalSpace R] [Preorder AR] [TopologicalRamseySpace R AR] : Prop where
  /-- Strong amalgamation (nonemptiness): if `depth A b ≤ m`, then `⟨b, B⟩_m^A` is nonempty for
  all `B ∈ approxSet m A`. -/
  strongAmalg_nonempty : ∀ {b : AR} {A : R} {m : ℕ},
    depth A b ≤ (m : ℕ∞) → ∀ B ∈ approxSet m A, (openSlice b B A m).Nonempty
  /-- Strong amalgamation (inclusion): if `B ≤ A` and `depth B b ≤ depth A b ≤ m`, then some
  `B' ∈ approxSet m A` satisfies `⟨b, B'⟩_m^A ⊆ ⟨b, B⟩_m^A`. -/
  strongAmalg_subset : ∀ {b : AR} {A B : R} {m : ℕ},
    B ≤ A → depth B b ≤ depth A b → depth A b ≤ (m : ℕ∞) →
    ∃ B' ∈ approxSet m A, openSlice b B' A m ⊆ openSlice b B A m

section ConstructorFromStrongAmalg

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  (nonempty_space : Nonempty R) (approx : ℕ → R → AR)
  (surj_approx : ∀ a : AR, ∃ (n : ℕ) (A : R), approx n A = a)
  (approx_zero_eq : ∀ A B : R, approx 0 A = approx 0 B)
  (eq_of_forall_approx_eq : ∀ {A B : R}, (∀ n : ℕ, approx n A = approx n B) → A = B)
  (approx_eq_imp : ∀ {n m : ℕ} {A B : R},
    approx n A = approx m B → n = m ∧ ∀ i < n, approx i A = approx i B)
  (finite_le_fin : ∀ b : AR, {a : AR | a ≤ b}.Finite)
  (le_iff_forall_exists_approx_le : ∀ {A B : R},
    A ≤ B ↔ ∀ n : ℕ, ∃ m : ℕ, approx n A ≤ approx m B)
  (exists_strictInitSeg_le : ∀ {a b c : AR},
    (∃ (n m : ℕ) (B : R), n < m ∧ approx n B = a ∧ approx m B = b) → b ≤ c →
    ∃ d : AR, (∃ (p q : ℕ) (C : R), p < q ∧ approx p C = d ∧ approx q C = c) ∧ a ≤ d)
  (strongAmalg_nonempty : ∀ {b : AR} {A B : R} {m : ℕ},
    (∃ j ≤ m, b ≤ approx j A) → B ≤ A → approx m B = approx m A →
    ∃ X : R, X ≤ B ∧ ∃ n : ℕ, approx n X = b ∧ ∀ j ≤ m, ¬ approx (n + 1) X ≤ approx j A)
  (strongAmalg_subset : ∀ {b : AR} {A B : R} {m : ℕ},
    B ≤ A → (∀ j : ℕ, b ≤ approx j A → ∃ i ≤ j, b ≤ approx i B) →
    (∃ j ≤ m, b ≤ approx j A) →
    ∃ B' : R, B' ≤ A ∧ approx m B' = approx m A ∧
      ∀ X : R, (X ≤ B' ∧ ∃ n : ℕ, approx n X = b ∧ ∀ j ≤ m, ¬ approx (n + 1) X ≤ approx j A) →
        (X ≤ B ∧ ∃ n : ℕ, approx n X = b ∧ ∀ j ≤ m, ¬ approx (n + 1) X ≤ approx j A))
  (pigeonhole_approx_succ : ∀ {B D : R} {a : AR} {k l : ℕ} (O : Set AR),
    approx l D = a → a ≤ approx k B → (∀ j < k, ¬ a ≤ approx j B) →
    ∃ A : R, A ≤ B ∧ approx k A = approx k B ∧
      ((∀ C : R, C ≤ A → approx l C = a → approx (l + 1) C ∈ O) ∨
       (∀ C : R, C ≤ A → approx l C = a → approx (l + 1) C ∉ O)))
  (isOpen_iff_approx : ∀ U : Set R,
    IsOpen U ↔ ∀ A ∈ U, ∃ n : ℕ, {B : R | approx n B = approx n A} ⊆ U)
  (closed_in_baire : ∀ α : ℕ → AR,
    (∀ n : ℕ, ∃ A : R, ∀ i ≤ n, approx i A = α i) → ∃ A : R, ∀ n : ℕ, approx n A = α n)

/-- Strong amalgamation implies amalgamation: any metrically closed combinatorial structure
satisfying metrization, strict finitization, strong amalgamation, and abstract pigeonhole forms
a `TopologicalRamseySpace`. -/
@[instance_reducible]
def mkTopologicalRamseySpaceOfStrongAmalg : TopologicalRamseySpace R AR where
  nonempty_space := nonempty_space
  approx := approx
  surj_approx := surj_approx
  approx_zero_eq := approx_zero_eq
  eq_of_forall_approx_eq := eq_of_forall_approx_eq
  approx_eq_imp := approx_eq_imp
  finite_le_fin := finite_le_fin
  le_iff_forall_exists_approx_le := le_iff_forall_exists_approx_le
  exists_initSeg_le_of_initSeg_of_le {a b c} hInit hbc := by
    rcases hInit with ⟨n, m, B, hnm, rfl, rfl⟩
    rcases hnm.eq_or_lt with rfl | hlt
    · obtain ⟨q, C, hCq⟩ := surj_approx c; exact ⟨c, ⟨q, q, C, le_rfl, hCq, hCq⟩, hbc⟩
    · obtain ⟨d, ⟨p, q, C, hpq, hCp, hCq⟩, had⟩ :=
        exists_strictInitSeg_le ⟨n, m, B, hlt, rfl, rfl⟩ hbc
      exact ⟨d, ⟨p, q, C, hpq.le, hCp, hCq⟩, had⟩
  matSet_nonempty_of_depth {B A a k} hak _ hAB hAk :=
    let ⟨X, hXA, n, hn, _⟩ := strongAmalg_nonempty ⟨k, le_rfl, hak⟩ hAB hAk; ⟨X, hXA, n, hn⟩
  exists_matSet_subset_of_le {A B a k} hAB hne hak hmin := by
    have hLen : ∀ {n m : ℕ} {C D : R}, approx n C ≤ approx m D → n ≤ m := by
      intro n; induction n with
      | zero => intro _ _ _ _; exact Nat.zero_le _
      | succ n ih =>
        intro m C D hle
        obtain ⟨d, ⟨p, q, E, hpq, rfl, hEq⟩, hnd⟩ :=
          exists_strictInitSeg_le ⟨n, n + 1, C, Nat.lt_succ_self n, rfl, rfl⟩ hle
        obtain ⟨rfl, hED⟩ := approx_eq_imp hEq
        exact Nat.succ_le_of_lt
          ((ih (show approx n C ≤ approx p D from hED p hpq ▸ hnd)).trans_lt hpq)
    rcases hne with ⟨C, hCA, l, hCl⟩
    obtain ⟨A', hA'B, hA'k, hSub⟩ := strongAmalg_subset (le_trans hCA hAB)
      (fun j hj ↦ ⟨l, hLen (show approx l C ≤ approx j B from hCl.symm ▸ hj), hCl ▸ le_rfl⟩)
      ⟨k, le_rfl, hak⟩
    obtain ⟨X₀, hX₀A', n₀, hn₀, _⟩ := strongAmalg_nonempty ⟨k, le_rfl, hak⟩ hA'B hA'k
    refine ⟨A', hA'B, hA'k, ⟨X₀, hX₀A', n₀, hn₀⟩, fun X ⟨hXA', n, hn⟩ ↦ ?_⟩
    obtain ⟨hXC, n', hn', _⟩ := hSub X ⟨hXA', n, hn, fun j hjk hle ↦ by
      obtain ⟨d, ⟨p, q, D, hpq, rfl, hDq⟩, had⟩ :=
        exists_strictInitSeg_le ⟨n, n + 1, X, Nat.lt_succ_self n, hn, rfl⟩ hle
      obtain ⟨rfl, hDB⟩ := approx_eq_imp hDq
      exact hmin p (hpq.trans_le hjk) (hDB p hpq ▸ had)⟩
    exact ⟨le_trans hXC hCA, n', hn'⟩
  pigeonhole_approx_succ := pigeonhole_approx_succ
  isOpen_iff_approx := isOpen_iff_approx
  closed_in_baire := closed_in_baire

/-- The space constructed by `mkTopologicalRamseySpaceOfStrongAmalg` satisfies both
`HasStrictFinitization` and `StrongTopologicalRamseySpace`. -/
theorem mkTopologicalRamseySpaceOfStrongAmalg_spec :
    let _ : TopologicalRamseySpace R AR := mkTopologicalRamseySpaceOfStrongAmalg nonempty_space
      approx surj_approx approx_zero_eq eq_of_forall_approx_eq approx_eq_imp finite_le_fin
      le_iff_forall_exists_approx_le exists_strictInitSeg_le strongAmalg_nonempty
      strongAmalg_subset pigeonhole_approx_succ isOpen_iff_approx closed_in_baire
    HasStrictFinitization R AR ∧ StrongTopologicalRamseySpace R AR := by
  let _ : TopologicalRamseySpace R AR := mkTopologicalRamseySpaceOfStrongAmalg nonempty_space
    approx surj_approx approx_zero_eq eq_of_forall_approx_eq approx_eq_imp finite_le_fin
    le_iff_forall_exists_approx_le exists_strictInitSeg_le strongAmalg_nonempty
    strongAmalg_subset pigeonhole_approx_succ isOpen_iff_approx closed_in_baire
  refine ⟨⟨fun hab hbc ↦ let ⟨d, hd, had⟩ :=
      exists_strictInitSeg_le (isStrictInitSegAR_iff_exists_lt.mp hab) hbc
      ⟨d, isStrictInitSegAR_iff_exists_lt.mpr hd, had⟩⟩,
    ⟨fun {b A m} hbm B hBA ↦ ?_, fun {b A B m} hBA hdep hbm ↦ ?_⟩⟩
  · obtain ⟨hBA_le, hBA_eq⟩ := mem_approxSet_iff.mp hBA
    obtain ⟨X, hXB, n, hn, hgt⟩ := strongAmalg_nonempty (depth_le_iff.mp hbm) hBA_le hBA_eq
    refine ⟨X, mem_openSlice_iff.mpr
      ⟨mem_matSet_iff.mpr ⟨hXB, n, hn⟩, lt_of_not_ge fun hle ↦ ?_⟩⟩
    obtain ⟨j, hjm, hj⟩ := depth_le_iff.mp hle
    exact hgt j hjm
      (eq_lengthAR_of_approx_eq (show TopologicalRamseySpace.approx n X = b from hn) ▸ hj)
  · obtain ⟨B', hB'A, hB'eq, hSub⟩ := strongAmalg_subset hBA
      (fun j hj ↦ depth_le_iff.mp (hdep.trans (depth_le_of_le_approx hj))) (depth_le_iff.mp hbm)
    refine ⟨B', mem_approxSet_iff.mpr ⟨hB'A, hB'eq⟩, fun X hX ↦ ?_⟩
    obtain ⟨hXB', hgt⟩ := mem_openSlice_iff.mp hX
    obtain ⟨hXB'_le, hXlen⟩ := mem_matSet_iff_le_and_approx_lengthAR.mp hXB'
    obtain ⟨hXB_le, n, hn, _⟩ := hSub X ⟨hXB'_le, lengthAR R b, hXlen, fun j hjm hj ↦
      (not_le_of_gt hgt) (depth_le_iff.mpr ⟨j, hjm, hj⟩)⟩
    exact mem_openSlice_iff.mpr ⟨mem_matSet_iff.mpr ⟨hXB_le, n, hn⟩, hgt⟩

end ConstructorFromStrongAmalg

section StrongProperties

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

/-- In any topological Ramsey space, the nonemptiness part of strong amalgamation holds if and
only if `approxImage (|a| + 1) a B` is infinite for every nonempty basic open set `[a, B]`. -/
theorem strongAmalg_nonempty_iff_infinite_approxImage :
    (∀ {b : AR} {A : R} {m : ℕ}, depth A b ≤ (m : ℕ∞) →
      ∀ B ∈ approxSet m A, (openSlice b B A m).Nonempty) ↔
    ∀ (a : AR) (B : R), (matSet a B).Nonempty →
      (approxImage (lengthAR R a + 1) a B).Infinite := by
  classical
  constructor
  · intro hStrong a B hne; by_contra hFin; rw [Set.not_infinite] at hFin
    obtain ⟨m₀, hm₀⟩ := ENat.ne_top_iff_exists.mp (depth_lt_top_iff_matSet_nonempty.mpr hne).ne
    let m := max m₀ (hFin.toFinset.sup fun c ↦ (depth B c).toNat)
    obtain ⟨X, hX⟩ := hStrong (hm₀ ▸ Nat.cast_le.mpr (le_max_left _ _)) B (self_mem_approxSet m B)
    obtain ⟨hXB, hgt⟩ := mem_openSlice_iff.mp hX
    have hlt_top := depth_lt_top_iff.mpr
      ((le_iff_forall_exists_approx_le.mp (mem_matSet_iff.mp hXB).1) (lengthAR R a + 1))
    exact hgt.not_ge (by
      rw [← ENat.natCast_toNat hlt_top.ne, Nat.cast_le]
      exact (Finset.le_sup (f := fun x ↦ (depth B x).toNat)
        (hFin.mem_toFinset.mpr (mem_approxImage_iff.mpr ⟨X, hXB, rfl⟩))).trans (le_max_right _ _))
  · intro hInf b A m hbm B hBA
    have hbB := (depth_eq_of_mem_approxSet hbm hBA) ▸ lt_of_le_of_lt hbm (ENat.natCast_lt_top m)
    obtain ⟨_, hc_img, hc_not⟩ :=
      ((hInf b B (depth_lt_top_iff_matSet_nonempty.mp hbB)).sdiff (finite_depth_le A m)).nonempty
    obtain ⟨X, hXB, hXc⟩ := mem_approxImage_iff.mp hc_img
    exact ⟨X, mem_openSlice_iff.mpr ⟨hXB, hXc ▸ lt_of_not_ge hc_not⟩⟩

/-- Every nonempty basic open set `[a, B]` in a strong axiomatized topological Ramsey space has
infinite next-level approximation image `approxImage (|a| + 1) a B`. -/
theorem approxImage_infinite_of_strong [StrongTopologicalRamseySpace R AR]
    {a : AR} {B : R} (hne : (matSet a B).Nonempty) :
    (approxImage (lengthAR R a + 1) a B).Infinite :=
  strongAmalg_nonempty_iff_infinite_approxImage.mp
    (fun h ↦ StrongTopologicalRamseySpace.strongAmalg_nonempty h) a B hne

/-- Every nonempty basic open set `[a, B]` in a strong axiomatized topological Ramsey space is
infinite. -/
theorem matSet_infinite_of_strong [StrongTopologicalRamseySpace R AR]
    {a : AR} {B : R} (hne : (matSet a B).Nonempty) : (matSet a B).Infinite := fun hFin ↦
  approxImage_infinite_of_strong hne
    ((hFin.image (approx (lengthAR R a + 1))).subset fun _ hc ↦
      let ⟨D, hDB, hDc⟩ := mem_approxImage_iff.mp hc; ⟨D, hDB, hDc⟩)

/-- A strong axiomatized topological Ramsey space has no isolated points in
`ellentuckTopology R`. -/
theorem hasNoIsolatedPoints_of_strong [StrongTopologicalRamseySpace R AR] (A : R) :
    ¬ @IsOpen R (ellentuckTopology R) {A} := fun hOpen ↦ by
  obtain ⟨a, B, hA, hSub⟩ :=
    mem_nhds_ellentuckTopology_iff.mp (@IsOpen.mem_nhds R (ellentuckTopology R) _ _ hOpen rfl)
  exact matSet_infinite_of_strong ⟨A, hA⟩ ((Set.finite_singleton A).subset hSub)

end StrongProperties

section EllentuckStrongInstance

private lemma infSubNat_initFinset_eq {s : Finset ℕ} {A : InfSubNat}
    (h : IsNatInitialSegment s ↑A) : A.initialFinset s.card = s := by
  rw [isNatInitialSegment_coe_iff_eq_image_enum_Iio, ← InfSubNat.coe_initialFinset] at h
  exact (Finset.coe_injective h).symm

private lemma infSubNat_lengthAR_eq_card (b : Finset ℕ) : lengthAR InfSubNat b = b.card := by
  obtain ⟨A, hA⟩ := exists_approx_lengthAR InfSubNat b
  simpa only [approx_infSubNat, InfSubNat.card_initialFinset] using congrArg Finset.card hA

private lemma infSubNat_depth_le_iff {A : InfSubNat} {b : Finset ℕ} {m : ℕ} :
    depth A b ≤ (m : ℕ∞) ↔ b ⊆ A.initialFinset m := by
  rw [depth_le_iff]
  exact ⟨fun ⟨_, hnm, hn⟩ _ hx ↦ let ⟨hA, hlt⟩ := InfSubNat.mem_initialFinset.mp (hn hx)
      InfSubNat.mem_initialFinset.mpr ⟨hA, hlt.trans_le (A.enum_le_enum.mpr hnm)⟩,
    fun h ↦ ⟨m, le_rfl, h⟩⟩

private lemma infSubNat_initialFinset_succ {X : InfSubNat} {n : ℕ} :
    X.initialFinset (n + 1) = insert (X.enum n) (X.initialFinset n) := by
  ext y; simp only [Finset.mem_insert, InfSubNat.mem_initialFinset]
  exact ⟨fun ⟨hy, hlt⟩ ↦ (X.le_enum_of_lt_enum_succ hlt hy).eq_or_lt.imp_right (⟨hy, ·⟩),
    fun h ↦ h.elim (fun he ↦ he ▸ ⟨X.enum_mem n, X.enum_lt_enum.mpr (Nat.lt_succ_self n)⟩)
      fun ⟨hy, hlt⟩ ↦ ⟨hy, hlt.trans (X.enum_lt_enum.mpr (Nat.lt_succ_self n))⟩⟩

/-- The canonical Ellentuck space `Descriptive.InfSubNat` is a strong axiomatized topological
Ramsey space. -/
instance instStrongTopologicalRamseySpaceInfSubNat :
    StrongTopologicalRamseySpace InfSubNat (Finset ℕ) where
  strongAmalg_nonempty {b A m} hbm B hBA := by
    have hBA_init : B.initialFinset m = A.initialFinset m := (mem_approxSet_iff.mp hBA).2
    have hbA : b ⊆ A.initialFinset m := infSubNat_depth_le_iff.mp hbm
    let X : InfSubNat := InfSubNat.appendFinset b (B.dropFinset (A.initialFinset m))
    have hXb_init : IsNatInitialSegment b ↑X := InfSubNat.isNatInitialSegment_appendFinset
      fun _ hx _ hy ↦ (InfSubNat.mem_dropFinset_iff.mp hy).2 _ (hbA hx)
    have hEnum_not_b : X.enum b.card ∉ b := fun hmem ↦ (InfSubNat.mem_initialFinset.mp (by
      rw [infSubNat_initFinset_eq hXb_init]; exact hmem)).2.false
    refine ⟨X, mem_openSlice_iff.mpr ⟨by rw [matSet_infSubNat_eq]; exact ⟨hXb_init, fun _ hx ↦
        (InfSubNat.mem_appendFinset_iff.mp hx).elim
          (fun h ↦ (InfSubNat.mem_initialFinset.mp (hBA_init ▸ hbA h)).1)
          (fun h ↦ (InfSubNat.mem_dropFinset_iff.mp h).1)⟩, lt_of_not_ge fun hle ↦ ?_⟩⟩
    have hsub := infSubNat_depth_le_iff.mp hle
    rw [approx_infSubNat, infSubNat_lengthAR_eq_card, infSubNat_initialFinset_succ] at hsub
    exact ((InfSubNat.mem_dropFinset_iff.mp ((InfSubNat.mem_appendFinset_iff.mp
      (X.enum_mem b.card)).resolve_left hEnum_not_b)).2 _
      (hsub (Finset.mem_insert_self _ _))).false
  strongAmalg_subset {b A B m} hBA hdepth hbm := by
    have hbA : b ⊆ A.initialFinset m := infSubNat_depth_le_iff.mp hbm
    obtain ⟨mB, hmB⟩ := ENat.ne_top_iff_exists.mp
      (lt_of_le_of_lt (hdepth.trans hbm) (ENat.natCast_lt_top m)).ne
    have hbB_sub : (b : Set ℕ) ⊆ ↑B := fun _ hx ↦
      (InfSubNat.mem_initialFinset.mp ((depth_eq_coe_iff.mp hmB.symm).1 hx)).1
    let B' := InfSubNat.appendFinset (A.initialFinset m) (B.dropFinset (A.initialFinset m))
    have hB'_approx : B'.initialFinset m = A.initialFinset m := by
      simpa only [InfSubNat.card_initialFinset] using infSubNat_initFinset_eq
        (InfSubNat.isNatInitialSegment_appendFinset
          (B.finsetLtInfSub_dropFinset (A.initialFinset m)))
    have hB'_sub_A : (B' : Set ℕ) ⊆ ↑A := fun _ hx ↦ (InfSubNat.mem_appendFinset_iff.mp hx).elim
      (fun h ↦ (InfSubNat.mem_initialFinset.mp h).1)
      (fun h ↦ InfSubNat.le_iff_subset.mp hBA (InfSubNat.mem_dropFinset_iff.mp h).1)
    refine ⟨B', mem_approxSet_iff.mpr ⟨InfSubNat.le_iff_subset.mpr hB'_sub_A, hB'_approx⟩,
      fun X hX ↦ ?_⟩
    obtain ⟨hXB', hgt⟩ := mem_openSlice_iff.mp hX; rw [matSet_infSubNat_eq] at hXB'
    obtain ⟨hXb_init, hXB'_sub⟩ := hXB'; have hXb_eq := infSubNat_initFinset_eq hXb_init
    refine mem_openSlice_iff.mpr ⟨?_, hgt⟩
    rw [matSet_infSubNat_eq]; refine ⟨hXb_init, fun x hx ↦ ?_⟩
    rcases InfSubNat.mem_appendFinset_iff.mp (hXB'_sub hx) with hxAm | hxdrop
    · by_cases hxb : x ∈ b
      · exact hbB_sub hxb
      · have hx_ge : X.enum b.card ≤ x := by_contra fun hlt ↦
          hxb (hXb_eq ▸ InfSubNat.mem_initialFinset.mpr ⟨hx, not_le.mp hlt⟩)
        refine absurd (infSubNat_depth_le_iff.mpr ?_) (not_le_of_gt hgt)
        rw [approx_infSubNat, infSubNat_lengthAR_eq_card, infSubNat_initialFinset_succ, hXb_eq]
        exact Finset.insert_subset_iff.mpr ⟨InfSubNat.mem_initialFinset.mpr ⟨hB'_sub_A
          (hXB'_sub (X.enum_mem b.card)), hx_ge.trans_lt (InfSubNat.mem_initialFinset.mp hxAm).2⟩,
          hbA⟩
    · exact (InfSubNat.mem_dropFinset_iff.mp hxdrop).1

end EllentuckStrongInstance

end StrongTopologicalRamseySpace

/-! ### 3. Accepting Sets and the Small Lemma -/

section AcceptingSetAndSmallLemma

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

/-- The accepting set `S_b^Q = {D : R | ([b, D]).Nonempty ∧ [b, D] ⊆ Q}`. -/
def acceptingSet (Q : Set R) (b : AR) : Set R :=
  {D : R | (matSet b D).Nonempty ∧ matSet b D ⊆ Q}

/-- Definitional unfolding of `acceptingSet`. -/
theorem acceptingSet_def (Q : Set R) (b : AR) :
    acceptingSet Q b = {D : R | (matSet b D).Nonempty ∧ matSet b D ⊆ Q} := by rfl

/-- Membership characterization for `acceptingSet`. -/
@[simp, grind =]
theorem mem_acceptingSet_iff {Q : Set R} {b : AR} {D : R} :
    D ∈ acceptingSet Q b ↔ (matSet b D).Nonempty ∧ matSet b D ⊆ Q := by rfl

/-- **Small Lemma**: if `depth A d ≤ m` and `b ≤ d`, then some `B ∈ approxSet m A` makes
`⟨d, B⟩_m^A` either contained in or disjoint from `acceptingSet Q b`. -/
theorem small_lemma [HasStrictFinitization R AR] [StrongTopologicalRamseySpace R AR]
    (Q : Set R) (m : ℕ) (A : R) {b d : AR} (hdm : depth A d ≤ (m : ℕ∞)) (hbd : b ≤ d) :
    ∃ B ∈ approxSet m A,
      openSlice d B A m ⊆ acceptingSet Q b ∨ Disjoint (openSlice d B A m) (acceptingSet Q b) := by
  by_cases hDisj : Disjoint (openSlice d A A m) (acceptingSet Q b)
  · exact ⟨A, self_mem_approxSet m A, Or.inr hDisj⟩
  · obtain ⟨C, hC_slice, hC_acc⟩ := Set.not_disjoint_iff.mp hDisj
    obtain ⟨hCA, hCd_app⟩ :=
      mem_matSet_iff_le_and_approx_lengthAR.mp (mem_openSlice_iff.mp hC_slice).1
    obtain ⟨B, hBA, hsub⟩ := StrongTopologicalRamseySpace.strongAmalg_subset hCA
      (by rw [← hCd_app, depth_approx_self, hCd_app]; exact lengthAR_le_depth A d) hdm
    refine ⟨B, hBA, Or.inl fun D hD_slice ↦ ?_⟩
    obtain ⟨hDC, hDd_app⟩ :=
      mem_matSet_iff_le_and_approx_lengthAR.mp (mem_openSlice_iff.mp (hsub hD_slice)).1
    exact mem_acceptingSet_iff.mpr ⟨depth_lt_top_iff_matSet_nonempty.mp
        (depth_lt_top_iff.mpr ⟨lengthAR R d, hDd_app.symm ▸ hbd⟩),
      (matSet_mono_right b hDC).trans (mem_acceptingSet_iff.mp hC_acc).2⟩

end AcceptingSetAndSmallLemma

/-! ### 4. Abstract Matet Lemma -/

section AbstractMatetLemma

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

private lemma exists_depth_eq_ge_lengthAR [HasStrictFinitization R AR] {c b : AR} {A : R}
    (hcb : IsInitSegAR R c b) (hb : depth A b < ⊤) :
    ∃ m : ℕ, lengthAR R c ≤ m ∧ depth A b = (m : ℕ∞) :=
  let ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hb.ne
  ⟨m, hcb.lengthAR_le.trans (Nat.cast_le.mp (hm ▸ lengthAR_le_depth A b)), hm.symm⟩

private lemma depth_eq_of_approxSet_le {m k : ℕ} {Y Z : R} {b : AR}
    (hZY : Z ∈ approxSet m Y) (hk : k ≤ m) (hbZ : depth Z b = (k : ℕ∞)) : depth Y b = (k : ℕ∞) :=
  (depth_eq_of_approx_eq_of_depth_le (approx_eq_of_mem_approxSet_of_le hZY hk) hbZ.le).trans hbZ

private lemma exists_approxSet_forall_of_list {α : Type*} {m : ℕ} (Q : R → Prop)
    (hQ : ∀ {Y Z : R}, Z ∈ approxSet m Y → Q Y → Q Z) (P : α → R → Prop)
    (hP : ∀ x {Y Z : R}, Q Y → Z ∈ approxSet m Y → P x Y → P x Z)
    (hStep : ∀ X : R, Q X → ∀ x : α, ∃ Y ∈ approxSet m X, P x Y)
    (L : List α) (X : R) (hQX : Q X) : ∃ Y ∈ approxSet m X, ∀ x ∈ L, P x Y := by
  induction L generalizing X with
  | nil => exact ⟨X, self_mem_approxSet m X, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons x L ih =>
    obtain ⟨Y₁, hY₁X, hP₁⟩ := ih X hQX; obtain ⟨Y₂, hY₂Y₁, hPx⟩ := hStep Y₁ (hQ hY₁X hQX) x
    exact ⟨Y₂, mem_approxSet_trans hY₂Y₁ hY₁X, fun y hy ↦ (List.mem_cons.mp hy).elim
      (fun h ↦ h ▸ hPx) (fun hyL ↦ hP y (hQ hY₁X hQX) hY₂Y₁ (hP₁ y hyL))⟩

private lemma exists_approxSet_subset_of_matSet_sub {b : AR} {X₀ E : R} {Q_i : Set R}
    (hX₀E : X₀ ∈ matSet b E) (hSub : matSet b X₀ ⊆ Q_i) :
    depth E b < ⊤ ∧ ∃ D ∈ approxSet (depth E b).toNat E, matSet b D ⊆ Q_i := by
  have hbE := depth_lt_top_iff_matSet_nonempty.mpr ⟨X₀, hX₀E⟩
  obtain ⟨D, hDE, -, hDsub⟩ := exists_mem_approxSet_matSet_subset (mem_matSet_iff.mp hX₀E).1
    ⟨X₀, mem_matSet_iff.mpr ⟨le_rfl, (mem_matSet_iff.mp hX₀E).2⟩⟩
    (ENat.natCast_toNat hbE.ne).symm
  exact ⟨hbE, D, hDE, hDsub.trans hSub⟩

private lemma abstract_matet_fusion1 [HasStrictFinitization R AR]
    [StrongTopologicalRamseySpace R AR] (a : AR) (A₀ : R) (Q : ℕ → Set R) :
    ∃ (seq : ℕ → R) (hF : IsGenFusionSeq (fun k ↦ lengthAR R a + k) seq),
      hF.limit ∈ approxSet (lengthAR R a) A₀ ∧
      ∀ (k i : ℕ) (b d : AR), i ≤ k → IsInitSegAR R a b → IsInitSegAR R a d →
        depth (seq k) d ≤ ((lengthAR R a + k : ℕ) : ℕ∞) → b ≤ d →
        openSlice d (seq (k + 1)) (seq k) (lengthAR R a + k) ⊆ acceptingSet (Q i) b ∨
        Disjoint (openSlice d (seq (k + 1)) (seq k) (lengthAR R a + k))
          (acceptingSet (Q i) b) := by
  classical
  let n : ℕ → ℕ := fun k ↦ lengthAR R a + k
  let Good k X Y i b d : Prop := i ≤ k → IsInitSegAR R a b → IsInitSegAR R a d →
    depth X d ≤ (n k : ℕ∞) → b ≤ d → openSlice d Y X (n k) ⊆ acceptingSet (Q i) b ∨
    Disjoint (openSlice d Y X (n k)) (acceptingSet (Q i) b)
  have hStep : ∀ k X, ∃ Y ∈ approxSet (n k) X, ∀ i b d, Good k X Y i b d := fun k X ↦ by
    let Ffin := (finite_depth_le X (n k)).toFinset
    obtain ⟨Y, hYX, hL⟩ := exists_approxSet_forall_of_list
      (fun W ↦ approx (n k) W = approx (n k) X) (fun hZY hY ↦ (mem_approxSet_iff.mp hZY).2.trans hY)
      (fun (p : (AR × AR) × ℕ) Y ↦ Good k X Y p.2 p.1.1 p.1.2)
      (fun p _ _ _ hZY hPY h1 h2 h3 h4 h5 ↦
        have hSub := openSlice_mono_right p.1.2 X (n k) (mem_approxSet_iff.mp hZY).1
        (hPY h1 h2 h3 h4 h5).imp (hSub.trans ·) (·.mono_left hSub))
      (fun W hWX p ↦ by
        by_cases hp : p.2 ≤ k ∧ IsInitSegAR R a p.1.1 ∧ IsInitSegAR R a p.1.2 ∧
            depth X p.1.2 ≤ (n k : ℕ∞) ∧ p.1.1 ≤ p.1.2
        · obtain ⟨Y, hYW, hAlt⟩ := small_lemma (Q p.2) (n k) W
            ((depth_eq_of_approx_eq_of_depth_le hWX.symm hp.2.2.2.1) ▸ hp.2.2.2.1) hp.2.2.2.2
          exact ⟨Y, hYW, fun _ _ _ _ _ ↦ openSlice_eq_of_approx_eq p.1.2 Y hWX ▸ hAlt⟩
        · exact ⟨W, self_mem_approxSet (n k) W,
            fun h1 h2 h3 h4 h5 ↦ absurd ⟨h1, h2, h3, h4, h5⟩ hp⟩)
      ((Ffin.product Ffin).product (Finset.range (k + 1))).toList X rfl
    refine ⟨Y, hYX, fun i b d hi hab had hd hle ↦ hL ((b, d), i) ?_ hi hab had hd hle⟩
    have hb : depth X b ≤ (n k : ℕ∞) :=
      let ⟨j, hjn, hj⟩ := depth_le_iff.mp hd; depth_le_iff.mpr ⟨j, hjn, le_trans hle hj⟩
    exact Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr hb, (Set.Finite.mem_toFinset _).mpr hd⟩,
      Finset.mem_range.mpr (Nat.lt_succ_of_le hi)⟩)
  let seq : ℕ → R := Nat.rec A₀ fun k X ↦ (hStep k X).choose
  have hF : IsGenFusionSeq n seq := isGenFusionSeq_iff.mpr
    ⟨fun _ _ h ↦ Nat.add_lt_add_left h (lengthAR R a), fun k ↦ (hStep k (seq k)).choose_spec.1⟩
  exact ⟨seq, hF, hF.limit_mem 0, fun k ↦ (hStep k (seq k)).choose_spec.2⟩

private lemma abstract_matet_claims [HasStrictFinitization R AR]
    [StrongTopologicalRamseySpace R AR] (a : AR) (Q : ℕ → Set R) {seq1 : ℕ → R}
    (hF1 : IsGenFusionSeq (fun k ↦ lengthAR R a + k) seq1)
    (hF1_prop : ∀ (k i : ℕ) (b d : AR), i ≤ k → IsInitSegAR R a b → IsInitSegAR R a d →
      depth (seq1 k) d ≤ ((lengthAR R a + k : ℕ) : ℕ∞) → b ≤ d →
      openSlice d (seq1 (k + 1)) (seq1 k) (lengthAR R a + k) ⊆ acceptingSet (Q i) b ∨
      Disjoint (openSlice d (seq1 (k + 1)) (seq1 k) (lengthAR R a + k))
        (acceptingSet (Q i) b))
    {i ℓ : ℕ} {c : AR} {E : R} (hEB : E ∈ matSet a hF1.limit) (hEi : E ∉ Q i)
    (hℓ_ge : lengthAR R a ≤ ℓ) (hc_eq : c = approx ℓ E)
    (hℓ_max : ((lengthAR R a + i : ℕ) : ℕ∞) < depth hF1.limit (approx (ℓ + 1) E)) :
    let T b := {q : AR | q ∈ approxImage (lengthAR R b + 1) b E ∧ matSet q E ⊆ Q i}
    let K b := {D : R | D ∈ approxSet (depth E b).toNat E ∧ matSet b D ⊆ Q i}
    (∀ b, IsInitSegAR R c b → depth E b < ⊤ →
      ((K b).Nonempty ↔ T b = approxImage (lengthAR R b + 1) b E)) ∧
    (∀ b, IsInitSegAR R c b → depth E b < ⊤ → (K b).Nonempty →
      b ≠ c ∧ ∃ b_prev, IsInitSegAR R c b_prev ∧ IsStrictInitSegAR R b_prev b ∧
        lengthAR R b_prev + 1 = lengthAR R b ∧ depth E b_prev < ⊤ ∧ b ∈ T b_prev) := by
  intro T K; let B := hF1.limit
  obtain ⟨hEB_le, hEa_app⟩ := mem_matSet_iff_le_and_approx_lengthAR.mp hEB
  have hac : IsInitSegAR R a c :=
    isInitSegAR_iff.mpr ⟨lengthAR R a, ℓ, E, hℓ_ge, hEa_app, hc_eq.symm⟩
  have hClaim2 : ∀ b, IsInitSegAR R c b → depth E b < ⊤ →
      K b = approxSet (depth E b).toNat E ∨ K b = ∅ := fun b hcb hbE ↦ by
    by_cases hKne : (K b).Nonempty
    · left; obtain ⟨D, hD_mem, hDb_sub⟩ := hKne; let mEb := (depth E b).toNat
      have hmEb : depth E b = (mEb : ℕ∞) := (ENat.natCast_toNat hbE.ne).symm
      let d := approx mEb E; have hbd_fin : b ≤ d := (depth_eq_coe_iff.mp hmEb).1
      obtain ⟨hDE_le, hDd_app⟩ := mem_approxSet_iff.mp hD_mem; have hab := hac.trans hcb
      have hdB_lt := depth_lt_top_iff.mpr ((le_iff_forall_exists_approx_le.mp hEB_le) mEb)
      let mBd := (depth B d).toNat
      have hmBd : depth B d = (mBd : ℕ∞) := (ENat.natCast_toNat hdB_lt.ne).symm
      let k := max mBd (lengthAR R a + i) - lengthAR R a
      have hdB_nk : depth B d ≤ ((lengthAR R a + k : ℕ) : ℕ∞) := by
        rw [hmBd, Nat.cast_le]; dsimp [k]; omega
      have hBk := (mem_approxSet_iff.mp (hF1.limit_mem k)).2.symm
      have hSliceSub : openSlice d B B (lengthAR R a + k) ⊆
          openSlice d (seq1 (k + 1)) (seq1 k) (lengthAR R a + k) := by
        rw [← openSlice_eq_of_approx_eq d B hBk]
        exact openSlice_mono_right d (seq1 k) _ (mem_approxSet_iff.mp (hF1.limit_mem (k + 1))).1
      have hAltB := (hF1_prop k i b d (by dsimp [k]; omega) hab (isInitSegAR_iff.mpr
          ⟨lengthAR R a, mEb, E,
            hab.lengthAR_le.trans (Nat.cast_le.mp (hmEb ▸ lengthAR_le_depth E b)),
            hEa_app, rfl⟩)
        ((depth_eq_of_approx_eq_of_depth_le hBk.symm hdB_nk).symm ▸ hdB_nk) hbd_fin).imp
        (hSliceSub.trans ·) (·.mono_left hSliceSub)
      have hE_and_D : E ∈ openSlice d B B (lengthAR R a + k) ∧
          ∃ D' ∈ openSlice d B B (lengthAR R a + k), D' ∈ acceptingSet (Q i) b := by
        by_cases hCase : lengthAR R a + i ≤ mBd
        · rw [openSlice_eq_matSet_of_depth_eq
            (by rw [hmBd, show lengthAR R a + k = mBd by dsimp [k]; omega])]
          exact ⟨mem_matSet_iff.mpr ⟨hEB_le, mEb, rfl⟩, D,
            mem_matSet_iff.mpr ⟨le_trans hDE_le hEB_le, mEb, hDd_app⟩,
            mem_acceptingSet_iff.mpr ⟨depth_lt_top_iff_matSet_nonempty.mp
              (depth_lt_top_iff.mpr ⟨mEb, hDd_app.symm ▸ hbd_fin⟩), hDb_sub⟩⟩
        · have hbc : b = c := by_contra fun hne ↦ by
            have h1 := (isStrictInitSegAR_iff.mpr ⟨hcb, Ne.symm hne⟩).lengthAR_lt
            have hc_len : lengthAR R c = ℓ := hc_eq ▸ lengthAR_approx ℓ E
            have h2 := lengthAR_le_depth E b; rw [hmEb, Nat.cast_le] at h2
            exact (lt_of_lt_of_le hℓ_max ((hmBd ▸ depth_mono_initSeg (isInitSegAR_iff.mpr
              ⟨ℓ + 1, mEb, E, by omega, rfl, rfl⟩)).trans
              (Nat.cast_le.mpr (not_le.mp hCase).le))).false
          have hmEc : mEb = ℓ := Nat.cast_injective
            (hmEb.symm.trans (by simpa only [hbc, hc_eq] using depth_approx_self ℓ E))
          have hdc : d = c := by dsimp [d]; rw [hmEc, hc_eq]
          obtain ⟨_, hq_img, hq_not⟩ := ((approxImage_infinite_of_strong (a := c) (B := D)
              ⟨D, mem_matSet_iff.mpr
                ⟨le_rfl, ℓ, by rw [← hmEc]; exact hDd_app.trans hdc⟩⟩).sdiff
            (finite_depth_le B (lengthAR R a + i))).nonempty
          obtain ⟨D', hD'D, hD'q⟩ := mem_approxImage_iff.mp hq_img
          rw [hdc, show lengthAR R a + k = lengthAR R a + i by dsimp [k]; omega]
          refine ⟨mem_openSlice_iff.mpr ⟨mem_matSet_iff.mpr ⟨hEB_le, ℓ, hc_eq.symm⟩,
              by rw [hc_eq, lengthAR_approx]; exact hℓ_max⟩, D',
            mem_openSlice_iff.mpr
              ⟨mem_matSet_iff.mpr
                  ⟨le_trans (mem_matSet_iff.mp hD'D).1 (le_trans hDE_le hEB_le),
                    (mem_matSet_iff.mp hD'D).2⟩,
                hD'q ▸ lt_of_not_ge hq_not⟩, ?_⟩
          rw [hbc]; exact mem_acceptingSet_iff.mpr
            ⟨⟨D', mem_matSet_iff.mpr ⟨le_rfl, (mem_matSet_iff.mp hD'D).2⟩⟩,
              (matSet_mono_right c (mem_matSet_iff.mp hD'D).1).trans (hbc ▸ hDb_sub)⟩
      obtain ⟨hE_sl, D', hD'_sl, hD'_acc⟩ := hE_and_D
      ext D₁; refine ⟨And.left, fun hD₁ ↦ ⟨hD₁,
        (matSet_mono_right b (mem_approxSet_iff.mp hD₁).1).trans (mem_acceptingSet_iff.mp
          ((hAltB.resolve_right fun hDisj ↦
            Set.disjoint_left.mp hDisj hD'_sl hD'_acc) hE_sl)).2⟩⟩
    · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp hKne)
  refine ⟨fun b hcb hbE ↦ ⟨fun hKne ↦ ?_, fun hTeq ↦ ⟨E, self_mem_approxSet _ E,
      fun X hXE ↦ (hTeq.symm ▸ mem_approxImage_iff.mpr ⟨X, hXE, rfl⟩).2
        (mem_matSet_iff.mpr ⟨(mem_matSet_iff.mp hXE).1, lengthAR R b + 1, rfl⟩)⟩⟩,
    fun b hcb hbE hKne ↦ ?_⟩
  · have hEb_sub : matSet b E ⊆ Q i := (((hClaim2 b hcb hbE).resolve_right
      (Set.nonempty_iff_ne_empty.mp hKne)) ▸ self_mem_approxSet _ E).2
    ext q; refine ⟨And.left, fun hq_img ↦ ⟨hq_img, ?_⟩⟩
    obtain ⟨D, hDE, hDq⟩ := mem_approxImage_iff.mp hq_img
    exact (matSet_subset_matSet_of_isInitSegAR (isInitSegAR_iff.mpr ⟨lengthAR R b,
      lengthAR R b + 1, D, Nat.le_succ _, (mem_matSet_iff_le_and_approx_lengthAR.mp hDE).2,
      hDq⟩) le_rfl).trans hEb_sub
  · have hEb_sub : matSet b E ⊆ Q i := (((hClaim2 b hcb hbE).resolve_right
      (Set.nonempty_iff_ne_empty.mp hKne)) ▸ self_mem_approxSet _ E).2
    have hne : b ≠ c := fun he ↦
      hEi (hEb_sub (mem_matSet_iff.mpr ⟨le_rfl, ℓ, hc_eq.symm.trans he.symm⟩))
    have hcb_lt := (isStrictInitSegAR_iff.mpr ⟨hcb, Ne.symm hne⟩).lengthAR_lt
    obtain ⟨Yb, hYbE⟩ := depth_lt_top_iff_matSet_nonempty.mp hbE
    have hYb_app := (mem_matSet_iff_le_and_approx_lengthAR.mp hYbE).2
    let b_prev := approx (lengthAR R b - 1) Yb
    have hprev_succ : lengthAR R b_prev + 1 = lengthAR R b := by rw [lengthAR_approx]; omega
    have hStrict : IsStrictInitSegAR R b_prev b := isStrictInitSegAR_iff_exists_lt.mpr
      ⟨lengthAR R b - 1, lengthAR R b, Yb, by omega, rfl, hYb_app⟩
    exact ⟨hne, b_prev, isInitSegAR_iff.mpr ⟨lengthAR R c, lengthAR R b - 1, Yb, by omega,
        (isInitSegAR_iff_forall.mp hcb).2 Yb hYb_app, rfl⟩, hStrict, hprev_succ,
      lt_of_le_of_lt (depth_mono_initSeg hStrict.isInitSegAR) hbE,
      mem_approxImage_iff.mpr ⟨Yb, matSet_subset_matSet_of_isInitSegAR hStrict.isInitSegAR
        le_rfl hYbE, hprev_succ ▸ hYb_app⟩, hEb_sub⟩

private lemma abstract_matet_fusion2 [HasStrictFinitization R AR]
    {c : AR} {E : R} {Q_i : Set R} (hcE : approx (lengthAR R c) E = c)
    (hNotAll : ∀ b, IsInitSegAR R c b → depth E b < ⊤ →
      (∃ D ∈ approxSet (depth E b).toNat E, matSet b D ⊆ Q_i) →
      b ≠ c ∧ ∃ b_prev, IsInitSegAR R c b_prev ∧ IsStrictInitSegAR R b_prev b ∧
        lengthAR R b_prev + 1 = lengthAR R b ∧ depth E b_prev < ⊤ ∧
        b ∈ approxImage (lengthAR R b_prev + 1) b_prev E ∧ matSet b E ⊆ Q_i) :
    let T b := {q : AR | q ∈ approxImage (lengthAR R b + 1) b E ∧ matSet q E ⊆ Q_i}
    ∃ (seq : ℕ → R) (hF : IsGenFusionSeq (fun k ↦ lengthAR R c + k) seq),
      hF.limit ∈ matSet c E ∧
      ∀ (k : ℕ) (b : AR), IsInitSegAR R c b → depth (seq k) b = ((lengthAR R c + k : ℕ) : ℕ∞) →
        Disjoint (T b) (approxImage (lengthAR R b + 1) b (seq (k + 1))) := by
  classical
  intro T; let m : ℕ → ℕ := fun k ↦ lengthAR R c + k
  have hm_strict : StrictMono m := fun _ _ h ↦ Nat.add_lt_add_left h (lengthAR R c)
  let Inv k X : Prop := X ≤ E ∧ ∀ k' b', k' < k → IsInitSegAR R c b' →
    depth X b' = (m k' : ℕ∞) → Disjoint (T b') (approxImage (lengthAR R b' + 1) b' X)
  have hInv_mono : ∀ {k Y Z}, Z ∈ approxSet (m k) Y → Inv k Y → Inv k Z := fun hZY hQY ↦
    ⟨le_trans (mem_approxSet_iff.mp hZY).1 hQY.1, fun k' b' hk' hcb' hb'Z ↦
      (hQY.2 k' b' hk' hcb'
        (depth_eq_of_approxSet_le hZY (hm_strict.monotone hk'.le) hb'Z)).mono_right
        (approxImage_mono_right (mem_approxSet_iff.mp hZY).1)⟩
  have hStep : ∀ k X, Inv k X → ∃ Y ∈ approxSet (m k) X, ∀ b, IsInitSegAR R c b →
      depth Y b = (m k : ℕ∞) → Disjoint (T b) (approxImage (lengthAR R b + 1) b Y) :=
    fun k X hInvX ↦ by
    have hF_fin : {b : AR | IsInitSegAR R c b ∧ depth X b = (m k : ℕ∞)}.Finite :=
      (finite_depth_eq X (m k)).subset fun _ hb ↦ hb.2
    obtain ⟨Y, hYX, hL⟩ := exists_approxSet_forall_of_list (Inv k) hInv_mono
      (fun b Y ↦ IsInitSegAR R c b → depth Y b = (m k : ℕ∞) →
        Disjoint (T b) (approxImage (lengthAR R b + 1) b Y))
      (fun b _ _ _ hZY hPY hcb hbZ ↦ (hPY hcb (depth_eq_of_approxSet_le hZY le_rfl hbZ)).mono_right
        (approxImage_mono_right (mem_approxSet_iff.mp hZY).1))
      (fun Z hQZ b ↦ by
        by_cases hb : IsInitSegAR R c b ∧ depth Z b = (m k : ℕ∞)
        · obtain ⟨Y, hYZ, hAlt⟩ := exists_mem_approxSet_pigeonhole_approx_succ (T b) hb.2
          rcases hAlt with hSub | hDisj
          · exfalso; have hYE_le : Y ≤ E := le_trans (mem_approxSet_iff.mp hYZ).1 hQZ.1
            obtain ⟨W₀, hW₀Y⟩ := depth_lt_top_iff_matSet_nonempty.mp
              ((depth_eq_of_mem_approxSet hb.2.le hYZ).trans hb.2 ▸ ENat.natCast_lt_top _)
            obtain ⟨hbE_lt, D, hDE, hDW₀⟩ := exists_approxSet_subset_of_matSet_sub
              (matSet_mono_right b hYE_le hW₀Y)
              ((matSet_mono_right b (mem_matSet_iff.mp hW₀Y).1).trans fun W hWY ↦
                (hSub W hWY).2
                  (mem_matSet_iff.mpr
                    ⟨le_trans (mem_matSet_iff.mp hWY).1 hYE_le, lengthAR R b + 1, rfl⟩))
            obtain ⟨-, b_prev, hc_prev, hStrict, hlen, -, hb_img, hb_sub⟩ :=
              hNotAll b hb.1 hbE_lt ⟨D, hDE, hDW₀⟩
            have hZ_prev_lt :=
              depth_lt_depth_of_isStrictInitSegAR hStrict (hb.2 ▸ ENat.natCast_lt_top _)
            obtain ⟨m', hm'_ge, hm'⟩ :=
              exists_depth_eq_ge_lengthAR hc_prev (hZ_prev_lt.trans_le le_top)
            have hm'_lt : m' < m k := Nat.cast_lt.mp (hb.2 ▸ hm' ▸ hZ_prev_lt)
            obtain ⟨W, hWZ⟩ :=
              depth_lt_top_iff_matSet_nonempty.mp (hb.2 ▸ ENat.natCast_lt_top (m k))
            exact Set.disjoint_left.mp (hQZ.2 (m' - lengthAR R c) b_prev (by dsimp [m] at *; omega)
              hc_prev (by dsimp [m]; rw [Nat.add_sub_of_le hm'_ge, hm'])) ⟨hb_img, hb_sub⟩
              (mem_approxImage_iff.mpr ⟨W, matSet_subset_matSet_of_isInitSegAR
                hStrict.isInitSegAR le_rfl hWZ,
                hlen ▸ (mem_matSet_iff_le_and_approx_lengthAR.mp hWZ).2⟩)
          · exact ⟨Y, hYZ, fun _ _ ↦ Set.disjoint_right.mpr fun _ hq hqT ↦
              let ⟨W, hWY, hWq⟩ := mem_approxImage_iff.mp hq; hDisj W hWY (hWq ▸ hqT)⟩
        · exact ⟨Z, self_mem_approxSet (m k) Z, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hb⟩)
      hF_fin.toFinset.toList X hInvX
    exact ⟨Y, hYX, fun b hcb hbY ↦ hL b (Finset.mem_toList.mpr (hF_fin.mem_toFinset.mpr
      ⟨hcb, depth_eq_of_approxSet_le hYX le_rfl hbY⟩)) hcb hbY⟩
  let state : ∀ k : ℕ, {X : R // Inv k X} := Nat.rec
    ⟨E, le_rfl, fun k' _ hk' ↦ False.elim (Nat.not_lt_zero k' hk')⟩ fun k s ↦
      let h := hStep k s.1 s.2
      ⟨h.choose, (hInv_mono h.choose_spec.1 s.2).1, fun k' b' hk' hcb' hb' ↦
        (Nat.lt_succ_iff_lt_or_eq.mp hk').elim
          (fun hk'_lt ↦ (hInv_mono h.choose_spec.1 s.2).2 k' b' hk'_lt hcb' hb')
          (fun hEq ↦ h.choose_spec.2 b' hcb' (hEq ▸ hb'))⟩
  have hF : IsGenFusionSeq m (fun k ↦ (state k).1) :=
    isGenFusionSeq_iff.mpr ⟨hm_strict, fun k ↦ (hStep k (state k).1 (state k).2).choose_spec.1⟩
  refine ⟨fun k ↦ (state k).1, hF, ?_, fun k b hcb hb ↦ (state (k + 1)).2.2 k b
    (Nat.lt_succ_self k) hcb ((depth_eq_of_mem_approxSet hb.le
      (hStep k (state k).1 (state k).2).choose_spec.1).trans hb)⟩
  obtain ⟨h01, h02⟩ := mem_approxSet_iff.mp (hF.limit_mem 0)
  have h02' : approx (lengthAR R c) hF.limit = approx (lengthAR R c) E := by
    dsimp only [m, state] at h02; rwa [Nat.add_zero] at h02
  exact mem_matSet_iff.mpr ⟨h01, lengthAR R c, h02'.trans hcE⟩

/-- **Abstract Matet Lemma**: if no `[a, B]` (`B ∈ [a, A]`) is contained in `⋂ i, Q i`, then
some `i` and nonempty `[c, C] ⊆ [a, A]` (`C ∈ [a, A]`, `|a| ≤ |c| ≤ |a| + i`) avoid every
nonempty sub-basic open `[d, D] ⊆ [c, C]` being contained in `Q i`. -/
theorem abstract_matet_lemma [HasStrictFinitization R AR] [StrongTopologicalRamseySpace R AR]
    (a : AR) (A : R) (hne : (matSet a A).Nonempty) (Q : ℕ → Set R)
    (hnot : ∀ B ∈ matSet a A, ¬ (matSet a B ⊆ ⋂ i : ℕ, Q i)) :
    ∃ (i : ℕ) (c : AR) (C : R),
      C ∈ matSet a A ∧ (matSet c C).Nonempty ∧ matSet c C ⊆ matSet a A ∧
      lengthAR R a ≤ lengthAR R c ∧ lengthAR R c ≤ lengthAR R a + i ∧
      ∀ (d : AR) (D : R), (matSet d D).Nonempty → matSet d D ⊆ matSet c C →
        ¬ (matSet d D ⊆ Q i) := by
  classical
  obtain ⟨A₀, hA₀A⟩ := hne; obtain ⟨hA₀_le, hA₀a⟩ := mem_matSet_iff_le_and_approx_lengthAR.mp hA₀A
  obtain ⟨seq1, hF1, hBA₀, hF1_prop⟩ := abstract_matet_fusion1 a A₀ Q; let B := hF1.limit
  obtain ⟨hBA₀_le, hBA₀_eq⟩ := mem_approxSet_iff.mp hBA₀
  have hBA : B ∈ matSet a A :=
    mem_matSet_iff_le_and_approx_lengthAR.mpr ⟨le_trans hBA₀_le hA₀_le, hBA₀_eq.trans hA₀a⟩
  obtain ⟨E, hEB, hE_not⟩ := Set.not_subset.mp (hnot B hBA)
  simp only [Set.mem_iInter, not_forall] at hE_not; obtain ⟨i, hEi⟩ := hE_not
  let Lset := (Finset.range (lengthAR R a + i + 1)).filter
    fun m ↦ depth B (approx m E) ≤ ((lengthAR R a + i : ℕ) : ℕ∞)
  have hLa_mem : lengthAR R a ∈ Lset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
    rw [(mem_matSet_iff_le_and_approx_lengthAR.mp hEB).2.trans
      (mem_matSet_iff_le_and_approx_lengthAR.mp hBA).2.symm, depth_approx_self]
    exact Nat.cast_le.mpr (Nat.le_add_right _ _)⟩
  let ℓ := Lset.max' ⟨lengthAR R a, hLa_mem⟩
  have hℓ_ge : lengthAR R a ≤ ℓ := Lset.le_max' (lengthAR R a) hLa_mem
  have hℓ_le : ℓ ≤ lengthAR R a + i :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Lset.max'_mem _)).1)
  have hℓ_max : ((lengthAR R a + i : ℕ) : ℕ∞) < depth B (approx (ℓ + 1) E) := by
    by_contra hle; rw [not_lt] at hle
    have h1 := lengthAR_le_depth B (approx (ℓ + 1) E); rw [lengthAR_approx] at h1
    have : ℓ + 1 ≤ lengthAR R a + i := Nat.cast_le.mp (h1.trans hle)
    exact (Nat.lt_succ_self ℓ).not_ge
      (Lset.le_max' (ℓ + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩))
  let c := approx ℓ E
  have hClaim := abstract_matet_claims a Q hF1 hF1_prop hEB hEi hℓ_ge rfl hℓ_max
  obtain ⟨seq2, hF2, hCE, hF2_prop⟩ :=
    abstract_matet_fusion2 (c := c) (Q_i := Q i) (by rw [lengthAR_approx]) hClaim.2
  let C := hF2.limit
  have hCB : C ∈ matSet c B := matSet_mono_right c (mem_matSet_iff.mp hEB).1 hCE
  have hac : IsInitSegAR R a c := isInitSegAR_iff.mpr
    ⟨lengthAR R a, ℓ, E, hℓ_ge, (mem_matSet_iff_le_and_approx_lengthAR.mp hEB).2, rfl⟩
  refine ⟨i, c, C,
    matSet_subset_matSet_of_isInitSegAR hac (mem_matSet_iff.mp hBA).1 hCB,
    ⟨C, mem_matSet_iff.mpr ⟨le_rfl, (mem_matSet_iff.mp hCE).2⟩⟩,
    matSet_subset_matSet_of_isInitSegAR hac
      (le_trans (mem_matSet_iff.mp hCB).1 (mem_matSet_iff.mp hBA).1),
    (lengthAR_approx ℓ E).symm ▸ hℓ_ge, (lengthAR_approx ℓ E).symm ▸ hℓ_le,
    fun d D hdD_ne hdD_sub hdD_Q ↦ ?_⟩
  obtain ⟨X₀, hX₀⟩ := hdD_ne; have hX₀C := hdD_sub hX₀
  have hX₀E := matSet_mono_right c (mem_matSet_iff.mp hCE).1 hX₀C
  let d' := if lengthAR R c ≤ lengthAR R d then d else c
  have hX₀c_app := (mem_matSet_iff_le_and_approx_lengthAR.mp hX₀C).2
  have hX₀d_app := (mem_matSet_iff_le_and_approx_lengthAR.mp hX₀).2
  have ⟨hcd', hX₀d', hd'D_Q⟩ :
      IsInitSegAR R c d' ∧ approx (lengthAR R d') X₀ = d' ∧ matSet d' D ⊆ Q i := by
    dsimp only [d']; split_ifs with hle
    · exact ⟨isInitSegAR_iff.mpr ⟨lengthAR R c, lengthAR R d, X₀, hle, hX₀c_app, hX₀d_app⟩,
        hX₀d_app, hdD_Q⟩
    · exact ⟨isInitSegAR_refl R c, hX₀c_app, (matSet_subset_matSet_of_isInitSegAR
        (isInitSegAR_iff.mpr ⟨lengthAR R d, lengthAR R c, X₀, (lt_of_not_ge hle).le,
          hX₀d_app, hX₀c_app⟩) le_rfl).trans hdD_Q⟩
  have hX₀_d'C : X₀ ∈ matSet d' C :=
    mem_matSet_iff_le_and_approx_lengthAR.mpr ⟨(mem_matSet_iff.mp hX₀C).1, hX₀d'⟩
  obtain ⟨mCd, hmCd_ge, hmCd⟩ :=
    exists_depth_eq_ge_lengthAR hcd' (depth_lt_top_iff_matSet_nonempty.mpr ⟨X₀, hX₀_d'C⟩)
  let k := mCd - lengthAR R c; have hmk : lengthAR R c + k = mCd := Nat.add_sub_of_le hmCd_ge
  have hseq2_d' : depth (seq2 k) d' = ((lengthAR R c + k : ℕ) : ℕ∞) :=
    (depth_eq_of_mem_approxSet_left (hmk ▸ hmCd.le) (hF2.limit_mem k)).trans (hmk ▸ hmCd)
  obtain ⟨hd'E_lt, D', hD'E, hD'_sub⟩ := exists_approxSet_subset_of_matSet_sub
    (mem_matSet_iff_le_and_approx_lengthAR.mpr ⟨(mem_matSet_iff.mp hX₀E).1, hX₀d'⟩)
    ((matSet_mono_right d' (mem_matSet_iff.mp hX₀).1).trans hd'D_Q)
  exact Set.disjoint_left.mp (hF2_prop k d' hcd' hseq2_d') (by
    rw [(hClaim.1 d' hcd' hd'E_lt).mp ⟨D', hD'E, hD'_sub⟩]
    exact mem_approxImage_iff.mpr
      ⟨X₀, mem_matSet_iff_le_and_approx_lengthAR.mpr ⟨(mem_matSet_iff.mp hX₀E).1, hX₀d'⟩, rfl⟩)
    (mem_approxImage_iff.mpr ⟨X₀, matSet_mono_right d'
      (mem_approxSet_iff.mp (hF2.limit_mem (k + 1))).1 hX₀_d'C, rfl⟩)

end AbstractMatetLemma

/-! ### 5. Alternative Proof of the Abstract Ellentuck Theorem -/

section AbstractEllentuckTheorems

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR] [HasStrictFinitization R AR] [StrongTopologicalRamseySpace R AR]

/-- **Abstract Ellentuck Theorem (Ramsey-null characterization)**: in any strong axiomatized
topological Ramsey space, Ramsey-null, nowhere dense, and meager sets in `ellentuckTopology R`
coincide. -/
theorem abstract_ellentuck_1 (X : Set R) :
    List.TFAE [IsRamseyNull X, @IsNowhereDense R (ellentuckTopology R) X,
      @IsMeagre R (ellentuckTopology R) X] := by
  tfae_have 1 → 2 := isNowhereDense_ellentuckTopology_of_isRamseyNull
  tfae_have 2 → 3 := @IsNowhereDense.isMeagre R (ellentuckTopology R) X
  tfae_have 3 → 1 := by
    intro hX; rw [isRamseyNull_iff_matSet_nonempty]; intro a A hne
    by_contra hnot; push Not at hnot
    obtain ⟨𝒞, h𝒞_nd, h𝒞_cnt, hsub⟩ :=
      (@isMeagre_iff_countable_union_isNowhereDense R (ellentuckTopology R) X).mp hX
    rcases 𝒞.eq_empty_or_nonempty with rfl | h𝒞_ne
    · rw [Set.sUnion_empty, Set.subset_empty_iff] at hsub
      exact hnot hne.some (mem_matSet_iff.mp hne.some_mem).1
        ⟨hne.some, mem_matSet_iff.mpr ⟨le_rfl, (mem_matSet_iff.mp hne.some_mem).2⟩⟩
        (hsub ▸ disjoint_bot_right)
    · obtain ⟨f, rfl⟩ := h𝒞_cnt.exists_eq_range h𝒞_ne; rw [Set.sUnion_range] at hsub
      obtain ⟨i, c, C, -, hCc_ne, -, -, -, hAvoid⟩ := abstract_matet_lemma a A hne
        (fun i ↦ (f i)ᶜ) fun B hBA hSub ↦
          hnot B (mem_matSet_iff.mp hBA).1
            ⟨B, mem_matSet_iff.mpr ⟨le_rfl, (mem_matSet_iff.mp hBA).2⟩⟩
            (Set.disjoint_left.mpr fun _ hZB hZX ↦
              let ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub hZX)
              (Set.mem_iInter.mp (hSub hZB) i) hi)
      have hcl : matSet c C ⊆ @closure R (ellentuckTopology R) (f i) := fun V hVC ↦
        (@mem_closure_iff R (ellentuckTopology R) V (f i)).mpr fun U hU_open hVU ↦ by
          obtain ⟨e, E, hVE, hEU⟩ := mem_nhds_ellentuckTopology_iff.mp
            (@IsOpen.mem_nhds R (ellentuckTopology R) _ _ hU_open hVU)
          let n := max (lengthAR R c) (lengthAR R e)
          obtain ⟨W, hWdV, hW_mem⟩ := Set.not_subset.mp
            (hAvoid (approx n V) V ⟨V, mem_matSet_iff.mpr ⟨le_rfl, n, rfl⟩⟩
              (matSet_subset_matSet_of_isInitSegAR
                (isInitSegAR_iff.mpr ⟨lengthAR R c, n, V, le_max_left _ _,
                  (mem_matSet_iff_le_and_approx_lengthAR.mp hVC).2, rfl⟩)
                (mem_matSet_iff.mp hVC).1))
          exact ⟨W, ((matSet_subset_matSet_of_isInitSegAR (isInitSegAR_iff.mpr
            ⟨lengthAR R e, n, V, le_max_right _ _,
              (mem_matSet_iff_le_and_approx_lengthAR.mp hVE).2, rfl⟩)
            (mem_matSet_iff.mp hVE).1).trans hEU) hWdV,
            not_not.mp hW_mem⟩
      exact (h𝒞_nd (f i) (Set.mem_range_self i) ▸
        @interior_maximal R (ellentuckTopology R) _ _ hcl
          (isOpen_ellentuckTopology_matSet c C)) hCc_ne.some_mem
  tfae_finish

/-- **Abstract Ellentuck Theorem (Ramsey characterization)**: in any strong axiomatized
topological Ramsey space, completely Ramsey sets, abstract Baire sets, and Baire-measurable sets
in `ellentuckTopology R` coincide. -/
theorem abstract_ellentuck_2 (X : Set R) :
    List.TFAE [IsCompletelyRamsey X, HasAbstractBaire X,
      @BaireMeasurableSet R (ellentuckTopology R) X] := by
  tfae_have 1 → 2 := IsCompletelyRamsey.hasAbstractBaire
  tfae_have 2 → 3 := HasAbstractBaire.baireMeasurableSet_ellentuckTopology
  tfae_have 3 → 2 := by
    intro hX
    obtain ⟨O, hO_open, hEq⟩ :=
      (@BaireMeasurableSet.iff_residualEq_isOpen R (ellentuckTopology R) X).mp hX
    have hM_dense : @Dense R (ellentuckTopology R)
        (@closure R (ellentuckTopology R) (symmDiff X O))ᶜ :=
      (@interior_eq_empty_iff_dense_compl R (ellentuckTopology R) _).mp
        (((abstract_ellentuck_1 (symmDiff X O)).out 3 2).mp
          (Filter.mem_of_superset (Filter.eventuallyEqSet_iff.mp hEq) (fun _ hZ h ↦
            h.elim (fun h ↦ h.2 (hZ.mp h.1)) (fun h ↦ h.2 (hZ.mpr h.1))) :
            (symmDiff X O)ᶜ ∈ @residual R (ellentuckTopology R)))
    rw [hasAbstractBaire_iff]; intro a A hne
    obtain ⟨W, hWA, hWn⟩ := @Dense.inter_open_nonempty R (ellentuckTopology R) _ hM_dense
      (matSet a A) (isOpen_ellentuckTopology_matSet a A) hne
    obtain ⟨b, B, hWbB, hbB_sub⟩ := mem_nhds_ellentuckTopology_iff.mp
      (@IsOpen.mem_nhds R (ellentuckTopology R) _ _
        (@IsOpen.inter R (ellentuckTopology R) _ _ (isOpen_ellentuckTopology_matSet a A)
          (@IsClosed.isOpen_compl R (ellentuckTopology R) _
            (@isClosed_closure R (ellentuckTopology R) _))) ⟨hWA, hWn⟩)
    have hDisjM : Disjoint (matSet b B) (symmDiff X O) := Set.disjoint_left.mpr fun _ hZbB hZM ↦
      (hbB_sub hZbB).2 (@subset_closure R (ellentuckTopology R) _ _ hZM)
    by_cases hIntO : (matSet b B ∩ O).Nonempty
    · obtain ⟨c, C, hW'cC, hcC_sub⟩ := mem_nhds_ellentuckTopology_iff.mp
        (@IsOpen.mem_nhds R (ellentuckTopology R) _ _
          (@IsOpen.inter R (ellentuckTopology R) _ _
            (isOpen_ellentuckTopology_matSet b B) hO_open) hIntO.some_mem)
      exact ⟨c, C, ⟨hIntO.some, hW'cC⟩, fun _ hZ ↦ (hbB_sub (hcC_sub hZ).1).1, Or.inl fun _ hZ ↦
        by_contra fun hZX ↦ Set.disjoint_left.mp hDisjM (hcC_sub hZ).1
          (Or.inr ⟨(hcC_sub hZ).2, hZX⟩)⟩
    · exact ⟨b, B, ⟨W, hWbB⟩, fun _ hZ ↦ (hbB_sub hZ).1, Or.inr (Set.disjoint_left.mpr
        fun z hZ hZX ↦ Set.disjoint_left.mp hDisjM hZ (Or.inl ⟨hZX, fun hO ↦ hIntO ⟨z, hZ, hO⟩⟩))⟩
  tfae_have 2 → 1 := by
    intro hBaire; by_contra hNotRam
    rw [isCompletelyRamsey_iff_matSet_nonempty] at hNotRam; push Not at hNotRam
    obtain ⟨a, A, hne, hNot⟩ := hNotRam; let Q₁ : ℕ → Set R := fun i ↦ if i = 0 then X else .univ
    obtain ⟨i₁, c₁, C, -, hCne₁, hc₁_sub, hLen₁_ge, hLen₁_le, hAvoid₁⟩ :=
      abstract_matet_lemma a A hne Q₁ fun B hBA hSub ↦
        (hNot B (mem_matSet_iff.mp hBA).1
          ⟨B, mem_matSet_iff.mpr ⟨le_rfl, (mem_matSet_iff.mp hBA).2⟩⟩).1
          (hSub.trans (Set.iInter_subset Q₁ 0))
    have hi₁ : i₁ = 0 := by_contra fun hne0 ↦
      hAvoid₁ c₁ C hCne₁ Subset.rfl (by simp only [Q₁, hne0, ↓reduceIte, Set.subset_univ])
    subst hi₁
    have hc₁_eq : c₁ = a := by
      obtain ⟨W, hWC⟩ := hCne₁; have h1 := (mem_matSet_iff_le_and_approx_lengthAR.mp hWC).2
      rw [show lengthAR R c₁ = lengthAR R a by omega,
        (mem_matSet_iff_le_and_approx_lengthAR.mp (hc₁_sub hWC)).2] at h1; exact h1.symm
    subst hc₁_eq
    obtain ⟨_, e, E, -, hEe_ne, heE_sub, -, -, hAvoid₂⟩ := abstract_matet_lemma c₁ C hCne₁
      (fun _ ↦ Xᶜ) fun B hBC hSub ↦
        (hNot B (mem_matSet_iff.mp (hc₁_sub hBC)).1
          ⟨B, mem_matSet_iff.mpr ⟨le_rfl, (mem_matSet_iff.mp hBC).2⟩⟩).2
          (Set.subset_compl_iff_disjoint_right.mp
            (hSub.trans (Set.iInter_subset (fun _ ↦ Xᶜ) 0)))
    obtain ⟨d, D, hdD_ne, hdD_sub, hAlt⟩ := (hasAbstractBaire_iff.mp hBaire) e E hEe_ne
    exact hAlt.elim
      (fun hdX ↦ hAvoid₁ d D hdD_ne (hdD_sub.trans heE_sub) (by simpa [Q₁] using hdX))
      fun hdDisj ↦ hAvoid₂ d D hdD_ne hdD_sub (Set.subset_compl_iff_disjoint_right.mpr hdDisj)
  tfae_finish

private lemma abstract_ellentuck_3_finset {ι : Type*} {s : Finset ι} {P : ι → Set R}
    (hP : ∀ i ∈ s, @BaireMeasurableSet R (ellentuckTopology R) (P i))
    {A : R} (hcov : cone A ⊆ ⋃ i ∈ s, P i) :
    ∃ H ∈ cone A, ∃ i ∈ s, cone H ⊆ P i := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty => exact absurd (hcov (self_mem_cone A)) (by simp)
  | @insert i₀ s hi₀ ih =>
    have hconeA : matSet (approx 0 A) A = cone A :=
      (approxSet_def 0 A).symm.trans (approxSet_zero A)
    obtain ⟨B, hBA, -, hAlt⟩ := (isCompletelyRamsey_iff_matSet_nonempty.mp
      (((abstract_ellentuck_2 (P i₀)).out 3 1).mp (hP i₀ (Finset.mem_insert_self i₀ s))))
      (approx 0 A) A (hconeA ▸ cone_nonempty A)
    rw [show matSet (approx 0 A) B = cone B by
      rw [approx_zero_eq A B, ← approxSet_def, approxSet_zero]] at hAlt
    refine hAlt.elim
      (fun hsub ↦ ⟨B, mem_cone_iff.mpr hBA, i₀, Finset.mem_insert_self i₀ s, hsub⟩)
      fun hdisj ↦ ?_
    obtain ⟨H, hHB, i, his, hHsub⟩ := ih (fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))
      fun X hXB ↦
        let ⟨i, hi, hXi⟩ :=
          Set.mem_iUnion₂.mp (hcov (mem_cone_iff.mpr (le_trans (mem_cone_iff.mp hXB) hBA)))
        (Finset.mem_insert.mp hi).elim
          (fun h ↦ absurd (h ▸ hXi) (Set.disjoint_left.mp hdisj hXB)) (Set.mem_biUnion · hXi)
    exact ⟨H, mem_cone_iff.mpr (le_trans (mem_cone_iff.mp hHB) hBA), i,
      Finset.mem_insert_of_mem his, hHsub⟩

/-- **Abstract Ellentuck Theorem (finite partition homogeneity)**: if `⋃ i, P i = Set.univ` is a
finite partition of `R` into Baire-measurable pieces in `ellentuckTopology R`, then some `H : R`
satisfies `cone H ⊆ P i`. -/
theorem abstract_ellentuck_3 {ι : Type*} [Finite ι] {P : ι → Set R}
    (hP : ∀ i : ι, @BaireMeasurableSet R (ellentuckTopology R) (P i))
    (hcov : (⋃ i : ι, P i) = Set.univ) : ∃ (H : R) (i : ι), cone H ⊆ P i := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨H, -, i, -, hsub⟩ := abstract_ellentuck_3_finset (fun i _ ↦ hP i)
    (A := (nonempty_space (R := R)).some) fun X _ ↦
      Set.mem_biUnion (Finset.mem_univ _) (Set.mem_iUnion.mp (hcov ▸ Set.mem_univ X)).choose_spec
  exact ⟨H, i, hsub⟩

/-- Finite `Fin k` specialization of `abstract_ellentuck_3`. -/
theorem abstract_ellentuck_3_fin {k : ℕ} {P : Fin k → Set R}
    (hP : ∀ i : Fin k, @BaireMeasurableSet R (ellentuckTopology R) (P i))
    (hcov : (⋃ i : Fin k, P i) = Set.univ) : ∃ (H : R) (i : Fin k), cone H ⊆ P i :=
  abstract_ellentuck_3 hP hcov

end AbstractEllentuckTheorems

end Papers.arxiv_2305_09611
