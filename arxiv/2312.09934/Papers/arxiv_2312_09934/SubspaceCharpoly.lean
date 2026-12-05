module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnat Masalkar, Anil Khairnar, Anita
   Lande, Lata Kadam, "On spectrum of the zero-divisor graph of matrix ring", arXiv:2312.09934,
   https://arxiv.org/abs/2312.09934. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.WeightedSpectrum.Equitable
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.CompleteLattice.Basic

import Mathlib.Tactic

/-!
# Disjoint Eigenspace Characteristic Polynomials and Matrix-Subspace Dimensions (`arXiv:2312.09934`)

Provides reusable linear-algebraic and polynomial-root lemmas for decomposing finite-dimensional
real endomorphisms into pairwise disjoint invariant eigenspaces, together with dimension formulas
for symmetric, skew-symmetric, zero-diagonal, and zero-row-sum matrix subspaces used in
`H4Spectrum.lean` and `FullGraphSpectrum.lean`.

## Main declarations

- **Disjoint eigenspace characteristic polynomial**: `finrank_iSup_fin_le`,
  `charpoly_eq_prod_of_disjoint_eigenspaces`, `disjoint_eigenspaces_of_ne`,
  `disjoint_of_sup_split`, `finrank_span_one_pi`, `finrank_ker_subtype_eq`.
- **Zero-sum vector lifts and matrix subspaces**: `zeroSumVecSubspace`, `symVecLift`,
  `skewVecLift`, `finrank_zeroSumVecSubspace`, `skewZeroRowSumSubspace`,
  `finrank_skewZeroRowSumSubspace`, `symZeroRowSumSubspace`, `finrank_symZeroRowSumSubspace`,
  `symZeroDiagSubspace`, `finrank_symZeroDiagSubspace`, `symZDZeroRowSumSubspace`,
  `finrank_symZDZeroRowSumSubspace`.
- **Factored polynomial root multisets**: `roots_mul_X_sub_C_pow`, `roots_five_factor_poly`.
-/

namespace Papers.arxiv_2312_09934

public section

open scoped Polynomial

section SubspaceCharpolyHelpers

/-- Subadditivity of `Module.finrank ℝ` over a finite indexed supremum of submodules. -/
theorem finrank_iSup_fin_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (n : ℕ) (U : Fin n → Submodule ℝ V) :
    Module.finrank ℝ (⨆ i : Fin n, U i : Submodule ℝ V) ≤ ∑ i : Fin n, Module.finrank ℝ (U i) := by
  induction n with
  | zero =>
    have hb : iSup U = ⊥ := iSup_of_empty U
    rw [hb, finrank_bot, Finset.univ_eq_empty, Finset.sum_empty]
  | succ r ih =>
    have heq : (⨆ i : Fin (r + 1), U i) = U 0 ⊔ ⨆ j : Fin r, U j.succ :=
      le_antisymm (iSup_le fun i ↦ Fin.cases le_sup_left
        (fun j ↦ le_sup_of_le_right (le_iSup (fun l : Fin r ↦ U l.succ) j)) i)
        (sup_le (le_iSup U 0) (iSup_le fun j ↦ le_iSup U j.succ))
    rw [heq, Fin.sum_univ_succ]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (U 0) (⨆ j : Fin r, U j.succ)
    have hih := ih (fun j ↦ U j.succ)
    omega

private lemma finrank_iSup_fin_eq_of_disjoint {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (r : ℕ) (U : Fin r → Submodule ℝ V)
    (hd : ∀ i : Fin r, Disjoint (U i) (⨆ j : Fin r, ⨆ (_ : j ≠ i), U j)) :
    Module.finrank ℝ (⨆ i : Fin r, U i : Submodule ℝ V) = ∑ i : Fin r, Module.finrank ℝ (U i) := by
  induction r with
  | zero =>
    have hb : iSup U = ⊥ := iSup_of_empty U
    rw [hb, finrank_bot, Finset.univ_eq_empty, Finset.sum_empty]
  | succ r ih =>
    have heq : (⨆ i : Fin (r + 1), U i : Submodule ℝ V) =
        U 0 ⊔ (⨆ j : Fin r, U j.succ : Submodule ℝ V) :=
      le_antisymm (iSup_le fun i ↦ Fin.cases le_sup_left
        (fun j ↦ le_sup_of_le_right (le_iSup (fun l : Fin r ↦ U l.succ) j)) i)
        (sup_le (le_iSup U 0) (iSup_le fun j ↦ le_iSup U j.succ))
    have hd0 : Disjoint (U 0) (⨆ j : Fin r, U j.succ : Submodule ℝ V) :=
      (hd 0).mono_right (iSup_le fun j ↦
        le_iSup_of_le j.succ (le_iSup (fun _ : j.succ ≠ 0 ↦ U j.succ) (Fin.succ_ne_zero j)))
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (U 0) (⨆ j : Fin r, U j.succ)
    rw [hd0.eq_bot, finrank_bot, add_zero] at hadd
    have hih := ih (fun j ↦ U j.succ) fun j ↦
      (hd j.succ).mono_right (iSup_le fun l ↦ iSup_le fun hlj ↦
        le_iSup_of_le l.succ (le_iSup (fun _ : l.succ ≠ j.succ ↦ U l.succ)
          ((Fin.succ_injective _).ne hlj)))
    rw [heq, Fin.sum_univ_succ]; linarith

/-- If a finite-dimensional real endomorphism has `k` mutually disjoint eigenspaces whose
dimensions sum to `Module.finrank ℝ V`, its characteristic polynomial is the product of
`(X - C (μ i)) ^ finrank ℝ (W i)`. -/
theorem charpoly_eq_prod_of_disjoint_eigenspaces {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (T : Module.End ℝ V) {k : ℕ} (W : Fin k → Submodule ℝ V)
    (μ : Fin k → ℝ)
    (hdisj : ∀ i : Fin k, Disjoint (W i) (⨆ j : Fin k, ⨆ (_ : j ≠ i), W j))
    (hsum : ∑ i : Fin k, Module.finrank ℝ (W i) = Module.finrank ℝ V)
    (heig : ∀ i : Fin k, ∀ x ∈ W i, T x = μ i • x) :
    T.charpoly = ∏ i : Fin k, (Polynomial.X - Polynomial.C (μ i)) ^ Module.finrank ℝ (W i) := by
  induction k generalizing V with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    have : Subsingleton V := Module.finrank_zero_iff.mp hsum.symm
    have hT : T = (0 : ℝ) • (1 : Module.End ℝ V) := Subsingleton.elim _ _
    rw [Finset.univ_eq_empty, Finset.prod_empty, hT, LinearMap.charpoly_smul_one, ← hsum, pow_zero]
  | succ m ih =>
    let S : Submodule ℝ V := W 0
    let R : Submodule ℝ V := ⨆ j : Fin m, W j.succ
    have hSR_disj : Disjoint S R := (hdisj 0).mono_right (iSup_le fun j ↦
      le_iSup_of_le j.succ (le_iSup (fun _ : j.succ ≠ 0 ↦ W j.succ) (Fin.succ_ne_zero j)))
    let W' : Fin m → Submodule ℝ R := fun j ↦ (W j.succ).comap R.subtype
    have hW'_map : ∀ j : Fin m, (W' j).map R.subtype = W j.succ := fun j ↦ by
      rw [Submodule.map_comap_subtype]
      exact inf_of_le_right (le_iSup (fun l : Fin m ↦ W l.succ) j)
    have hW'_finrank : ∀ j : Fin m, Module.finrank ℝ (W' j) = Module.finrank ℝ (W j.succ) :=
      fun j ↦ by
        rw [← hW'_map j]
        exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective R.subtype
          (Submodule.injective_subtype R) (W' j))
    have hW'_disj : ∀ j : Fin m, Disjoint (W' j) (⨆ l : Fin m, ⨆ (_ : l ≠ j), W' l) := by
      intro j; rw [Submodule.disjoint_def]; intro x hx1 hx2
      have hle : (⨆ l : Fin m, ⨆ (_ : l ≠ j), W' l).map R.subtype ≤
          ⨆ l : Fin (m + 1), ⨆ (_ : l ≠ j.succ), W l := by
        rw [Submodule.map_iSup]; refine iSup_le fun l ↦ ?_
        rw [Submodule.map_iSup]; refine iSup_le fun hlj ↦ ?_; rw [hW'_map l]
        exact le_iSup_of_le l.succ
          (le_iSup (fun _ : l.succ ≠ j.succ ↦ W l.succ) ((Fin.succ_injective _).ne hlj))
      exact Subtype.ext (Submodule.disjoint_def.mp (hdisj j.succ) (x : V) hx1 (hle ⟨x, hx2, rfl⟩))
    have hSR_fin := Submodule.finrank_sup_add_finrank_inf_eq S R
    rw [hSR_disj.eq_bot, finrank_bot, add_zero] at hSR_fin
    rw [Fin.sum_univ_succ] at hsum
    have hR_fin : Module.finrank ℝ R = ∑ j : Fin m, Module.finrank ℝ (W j.succ) :=
      finrank_iSup_fin_eq_of_disjoint m (fun j ↦ W j.succ) fun j ↦
        (hdisj j.succ).mono_right (iSup_le fun l ↦ iSup_le fun hlj ↦
          le_iSup_of_le l.succ (le_iSup (fun _ : l.succ ≠ j.succ ↦ W l.succ)
            ((Fin.succ_injective _).ne hlj)))
    have hSR_compl : IsCompl S R :=
      ⟨hSR_disj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq (by
        rw [hSR_fin, hR_fin, ← hsum]))⟩
    have hS_inv : ∀ x ∈ S, T x ∈ S := fun x hx ↦ by rw [heig 0 x hx]; exact S.smul_mem (μ 0) hx
    have hR_inv : ∀ x ∈ R, T x ∈ R := fun x hx ↦
      (Submodule.mem_iSup (fun j : Fin m ↦ W j.succ)).mp hx (R.comap T) fun j y hy ↦ by
        change T y ∈ R; rw [heig j.succ y hy]
        exact R.smul_mem (μ j.succ) (Submodule.mem_iSup_of_mem j hy)
    have hS_res : T.restrict hS_inv = μ 0 • (1 : Module.End ℝ S) := by
      ext ⟨x, hx⟩; exact heig 0 x hx
    rw [LinearMap.charpoly_eq_mul_of_isCompl_invariant T hSR_compl hS_inv hR_inv,
      hS_res, LinearMap.charpoly_smul_one,
      ih (T.restrict hR_inv) W' (fun j ↦ μ j.succ) hW'_disj
        (by simp only [hW'_finrank, hR_fin]) (fun j x hx ↦ Subtype.ext (heig j.succ (x : V) hx)),
      Fin.prod_univ_succ]
    simp only [hW'_finrank]; rfl

/-- Eigenspaces corresponding to pairwise distinct eigenvalues `μ i ≠ μ j` are mutually
disjoint from the span of the remaining eigenspaces. -/
theorem disjoint_eigenspaces_of_ne {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Module.End ℝ V) {k : ℕ} (W : Fin k → Submodule ℝ V) (μ : Fin k → ℝ)
    (heig : ∀ i : Fin k, ∀ x ∈ W i, T x = μ i • x)
    (hμ : ∀ i j : Fin k, i ≠ j → μ i ≠ μ j) :
    ∀ i : Fin k, Disjoint (W i) (⨆ j : Fin k, ⨆ (_ : j ≠ i), W j) := by
  classical
  intro i
  let F : Fin k → Module.End ℝ V := fun j ↦ T - μ j • (1 : Module.End ℝ V)
  have hcomm : ∀ a b : Fin k, Commute (F a) (F b) := fun a b ↦
    ((Commute.refl T).sub_right (Algebra.commute_algebraMap_right (μ b) T)).sub_left
      ((Algebra.commute_algebraMap_left (μ a) T).sub_right
        (Algebra.commute_algebraMap_left (μ a) (algebraMap ℝ (Module.End ℝ V) (μ b))))
  have hcomm_prod : ∀ (j : Fin k) (s : Finset (Fin k))
      (h : (s : Set (Fin k)).Pairwise (Function.onFun Commute F)),
      Commute (F j) (s.noncommProd F h) := by
    intro j s; induction s using Finset.induction_on with
    | empty => intro _; simp [Finset.noncommProd_empty]
    | @insert a s ha ihs =>
      intro h; rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
      exact (hcomm j a).mul_right (ihs (h.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))))
  let Q : Module.End ℝ V := (Finset.univ.erase i).noncommProd F fun a _ b _ _ ↦ hcomm a b
  have hker_other : ∀ j : Fin k, j ≠ i → W j ≤ LinearMap.ker Q := by
    intro j hji y hy; rw [LinearMap.mem_ker]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
    have hFy : F j y = 0 := by simp [F, heig j y hy]
    have hins1 : (Finset.univ.erase i).noncommProd F (fun a _ b _ _ ↦ hcomm a b) =
        (insert j ((Finset.univ.erase i).erase j)).noncommProd F
          (fun a _ b _ _ ↦ hcomm a b) := by
      congr 1; exact (Finset.insert_erase hj_mem).symm
    have hins2 : (insert j ((Finset.univ.erase i).erase j)).noncommProd F
        (fun a _ b _ _ ↦ hcomm a b) =
        F j * ((Finset.univ.erase i).erase j).noncommProd F (fun a _ b _ _ ↦ hcomm a b) :=
      Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase j _)
    have hcomm_j :
        F j * ((Finset.univ.erase i).erase j).noncommProd F (fun a _ b _ _ ↦ hcomm a b) =
        ((Finset.univ.erase i).erase j).noncommProd F (fun a _ b _ _ ↦ hcomm a b) * F j :=
      (hcomm_prod j ((Finset.univ.erase i).erase j) (fun a _ b _ _ ↦ hcomm a b)).eq
    change ((Finset.univ.erase i).noncommProd F fun a _ b _ _ ↦ hcomm a b) y = 0
    rw [hins1, hins2, hcomm_j]
    change (((Finset.univ.erase i).erase j).noncommProd F
      fun a _ b _ _ ↦ hcomm a b) (F j y) = 0
    rw [hFy, map_zero]
  have hact_i : ∀ x ∈ W i, Q x = (∏ j ∈ Finset.univ.erase i, (μ i - μ j)) • x := by
    intro x hx
    suffices hgen : ∀ s : Finset (Fin k),
        (h : (s : Set (Fin k)).Pairwise (Function.onFun Commute F)) →
        s.noncommProd F h x = (∏ j ∈ s, (μ i - μ j)) • x from hgen _ _
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp [Finset.noncommProd_empty]
    | @insert a s ha ihs =>
      intro hc
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
      change F a ((s.noncommProd F
        (hc.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))) x) = _
      rw [ihs (hc.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))),
        Finset.prod_insert ha, mul_comm, ← smul_smul]
      simp [F, heig i x hx, sub_smul]
  rw [Submodule.disjoint_def]; intro x hxi hxother
  have hQx0 : Q x = 0 := LinearMap.mem_ker.mp
    ((iSup_le fun j ↦ iSup_le fun hji ↦ hker_other j hji) hxother)
  rw [hact_i x hxi] at hQx0
  exact (smul_eq_zero.mp hQx0).resolve_left (Finset.prod_ne_zero_iff.mpr fun j hj ↦
    sub_ne_zero.mpr (hμ i j (Finset.mem_erase.mp hj).1.symm))

/-- If `C` and `D` are disjoint, `A` and `B` are disjoint, and `A, B ≤ C`, then `A` is
disjoint from `B ⊔ D`. -/
theorem disjoint_of_sup_split {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A B C D : Submodule ℝ V} (hCD : Disjoint C D) (hAB : Disjoint A B)
    (hAC : A ≤ C) (hBC : B ≤ C) :
    Disjoint A (B ⊔ D) := by
  rw [Submodule.disjoint_def]; intro x hxA hxBD
  rcases Submodule.mem_sup.mp hxBD with ⟨b, hb, d, hd, rfl⟩
  have hd0 : d = 0 := by
    have hdiff : b + d - b ∈ C := C.sub_mem (hAC hxA) (hBC hb)
    rw [add_sub_cancel_left] at hdiff; exact Submodule.disjoint_def.mp hCD d hdiff hd
  subst hd0; rw [add_zero] at hxA ⊢; exact Submodule.disjoint_def.mp hAB b hxA hb

/-- On any nonempty index type `α`, the span of the all-ones function `1 : α → ℝ` has
dimension `1`. -/
theorem finrank_span_one_pi (α : Type*) [Nonempty α] :
    Module.finrank ℝ (Submodule.span ℝ {(1 : α → ℝ)}) = 1 := by
  refine finrank_span_singleton fun h1 ↦ ?_
  obtain ⟨a₀⟩ := ‹Nonempty α›; have h0 := congrFun h1 a₀; simp at h0

/-- The kernel of a linear map `f : S →ₗ[ℝ] W` restricted to a submodule `S` has the same
dimension as `K ≤ S` when `LinearMap.ker f = K.comap S.subtype`. -/
theorem finrank_ker_subtype_eq {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {S : Submodule ℝ V} (f : S →ₗ[ℝ] W) (K : Submodule ℝ V)
    (hKS : K ≤ S) (hker : LinearMap.ker f = K.comap S.subtype) :
    Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ K := by
  have hmap : K = (K.comap S.subtype).map S.subtype :=
    (Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])).symm
  rw [hker]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective S.subtype
    (Submodule.injective_subtype S) (K.comap S.subtype))).trans
    (congrArg (fun M : Submodule ℝ V ↦ Module.finrank ℝ M) hmap.symm)

/-- Subspace of real vectors `f : ι → ℝ` whose entries sum to `0`. -/
@[expose] def zeroSumVecSubspace (ι : Type*) [Fintype ι] : Submodule ℝ (ι → ℝ) where
  carrier := {f | ∑ i : ι, f i = 0}
  add_mem' {f g} hf hg := by
    change ∑ i : ι, (f i + g i) = 0; rw [Finset.sum_add_distrib, hf, hg, add_zero]
  zero_mem' := by simp
  smul_mem' c {f} hf := by
    change ∑ i : ι, c * f i = 0; rw [← Finset.mul_sum, hf, mul_zero]

/-- Symmetric linear lift sending a zero-sum vector `f : ι → ℝ` to `(p, q) ↦ f p + f q`. -/
@[expose] def symVecLift (ι : Type*) [Fintype ι] :
    zeroSumVecSubspace ι →ₗ[ℝ] (ι × ι → ℝ) where
  toFun f x := f.1 x.1 + f.1 x.2
  map_add' _ _ := funext fun _ ↦ by simp only [Submodule.coe_add, Pi.add_apply]; ring
  map_smul' _ _ := funext fun _ ↦ by
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp]
theorem symVecLift_apply {ι : Type*} [Fintype ι] (f : zeroSumVecSubspace ι) (x : ι × ι) :
    symVecLift ι f x = f.1 x.1 + f.1 x.2 := rfl

/-- Skew-symmetric linear lift sending a zero-sum vector `g : ι → ℝ` to
`(p, q) ↦ g p - g q`. -/
@[expose] def skewVecLift (ι : Type*) [Fintype ι] :
    zeroSumVecSubspace ι →ₗ[ℝ] (ι × ι → ℝ) where
  toFun g x := g.1 x.1 - g.1 x.2
  map_add' _ _ := funext fun _ ↦ by simp only [Submodule.coe_add, Pi.add_apply]; ring
  map_smul' _ _ := funext fun _ ↦ by
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp]
theorem skewVecLift_apply {ι : Type*} [Fintype ι] (g : zeroSumVecSubspace ι) (x : ι × ι) :
    skewVecLift ι g x = g.1 x.1 - g.1 x.2 := rfl

/-- For any finite nonempty index type `ι`, `finrank ℝ (zeroSumVecSubspace ι) + 1 = card ι`. -/
theorem finrank_zeroSumVecSubspace (ι : Type*) [Fintype ι] [Nonempty ι] :
    Module.finrank ℝ (zeroSumVecSubspace ι) + 1 = Fintype.card ι := by
  classical
  let sumLin : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∑ i : ι, f i, map_add' := fun _ _ ↦ Finset.sum_add_distrib,
      map_smul' := fun c f ↦ by simp [Finset.mul_sum] }
  have hrange : LinearMap.range sumLin = ⊤ := by
    rw [eq_top_iff]; intro r _; obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨Pi.single i₀ r, by simp [sumLin]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker sumLin
  rw [hrange, show LinearMap.ker sumLin = zeroSumVecSubspace ι from rfl,
    finrank_top, Module.finrank_self, Module.finrank_pi, add_comm] at hrn
  exact hrn

private def symMatSubspace (ι : Type*) : Submodule ℝ (ι × ι → ℝ) where
  carrier := {X | ∀ p q : ι, X (p, q) = X (q, p)}
  add_mem' hx hy p q := by simp [hx p q, hy p q]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hx p q := by simp [hx p q]

private def skewMatSubspace (ι : Type*) : Submodule ℝ (ι × ι → ℝ) where
  carrier := {X | ∀ p q : ι, X (p, q) = -X (q, p)}
  add_mem' hx hy p q := by simp [hx p q, hy p q]; ring
  zero_mem' _ _ := by simp
  smul_mem' _ _ hx p q := by simp [hx p q]

/-- Subspace of symmetric `ι × ι` real matrices with vanishing diagonal entries. -/
@[expose] def symZeroDiagSubspace (ι : Type*) : Submodule ℝ (ι × ι → ℝ) where
  carrier := {X | (∀ p q : ι, X (p, q) = X (q, p)) ∧ ∀ p : ι, X (p, p) = 0}
  add_mem' hx hy := ⟨fun p q ↦ by simp [hx.1 p q, hy.1 p q], fun p ↦ by simp [hx.2 p, hy.2 p]⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  smul_mem' _ _ hx := ⟨fun p q ↦ by simp [hx.1 p q], fun p ↦ by simp [hx.2 p]⟩

private lemma finrank_symMatSubspace_and_skewMatSubspace (ι : Type*) [Fintype ι] :
    2 * Module.finrank ℝ (symMatSubspace ι) = Fintype.card ι * (Fintype.card ι + 1) ∧
    2 * Module.finrank ℝ (skewMatSubspace ι) = Fintype.card ι * (Fintype.card ι - 1) := by
  classical
  let m := Fintype.card ι
  let eqv : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let P_le := {p : Fin m × Fin m // p.1 ≤ p.2}
  let P_lt := {p : Fin m × Fin m // p.1 < p.2}
  let eSym : (P_le → ℝ) ≃ₗ[ℝ] symMatSubspace ι :=
    { toFun := fun f ↦
        ⟨fun x ↦ if h : eqv.symm x.1 ≤ eqv.symm x.2 then f ⟨(eqv.symm x.1, eqv.symm x.2), h⟩
          else f ⟨(eqv.symm x.2, eqv.symm x.1), le_of_not_ge h⟩, fun p q ↦ by
          dsimp only; by_cases hpq : eqv.symm p ≤ eqv.symm q
          · by_cases hqp : eqv.symm q ≤ eqv.symm p
            · have heq : p = q := eqv.symm.injective (le_antisymm hpq hqp); subst heq; rfl
            · simp [hpq, hqp]
          · simp [le_of_not_ge hpq, hpq]⟩
      invFun := fun X p ↦ X.1 (eqv p.1.1, eqv p.1.2)
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by dsimp; split_ifs <;> rfl
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by dsimp; split_ifs <;> rfl
      left_inv := fun _ ↦ funext fun ⟨⟨_, _⟩, hij⟩ ↦ by simp [hij]
      right_inv := fun X ↦ Subtype.ext <| funext fun ⟨p, q⟩ ↦ by
        dsimp only; split_ifs; · simp
        · simpa using (X.2 p q).symm }
  let eSkew : (P_lt → ℝ) ≃ₗ[ℝ] skewMatSubspace ι :=
    { toFun := fun f ↦
        ⟨fun x ↦ if h : eqv.symm x.1 < eqv.symm x.2 then f ⟨(eqv.symm x.1, eqv.symm x.2), h⟩
          else if h' : eqv.symm x.2 < eqv.symm x.1 then -f ⟨(eqv.symm x.2, eqv.symm x.1), h'⟩
          else 0, fun p q ↦ by
          dsimp only; by_cases hpq : eqv.symm p < eqv.symm q
          · simp [hpq, lt_asymm hpq]
          · by_cases hqp : eqv.symm q < eqv.symm p <;> simp [hpq, hqp]⟩
      invFun := fun X p ↦ X.1 (eqv p.1.1, eqv p.1.2)
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by dsimp; split_ifs <;> ring
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by dsimp; split_ifs <;> ring
      left_inv := fun _ ↦ funext fun ⟨⟨_, _⟩, hij⟩ ↦ by simp [hij]
      right_inv := fun X ↦ Subtype.ext <| funext fun ⟨p, q⟩ ↦ by
        dsimp only; split_ifs with h1 h2
        · simp
        · simp only [Equiv.apply_symm_apply]; have h := X.2 p q; linarith
        · have heq : p = q := eqv.symm.injective (le_antisymm (le_of_not_gt h2) (le_of_not_gt h1))
          subst heq; have h := X.2 p p; linarith }
  have hle_eq : Fintype.card P_le = Fintype.card P_lt + m := by
    let splitLe : P_le ≃ P_lt ⊕ Fin m :=
      { toFun := fun p ↦ if h : p.1.1 < p.1.2 then Sum.inl ⟨p.1, h⟩ else Sum.inr p.1.1
        invFun := Sum.elim (fun p ↦ ⟨p.1, le_of_lt p.2⟩) (fun i ↦ ⟨(i, i), le_rfl⟩)
        left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
          dsimp only; split_ifs with h; · rfl
          · have heq : i = j := le_antisymm hij (le_of_not_gt h); subst heq; rfl
        right_inv := fun s ↦ by rcases s with ⟨⟨_, _⟩, hij⟩ | _ <;> simp [*] }
    rw [Fintype.card_congr splitLe, Fintype.card_sum, Fintype.card_fin]
  have hprod_eq : m * m = 2 * Fintype.card P_lt + m := by
    let splitAll : (Fin m × Fin m) ≃ P_lt ⊕ (P_lt ⊕ Fin m) :=
      { toFun := fun p ↦ if h1 : p.1 < p.2 then Sum.inl ⟨p, h1⟩
          else if h2 : p.2 < p.1 then Sum.inr (Sum.inl ⟨(p.2, p.1), h2⟩)
          else Sum.inr (Sum.inr p.1)
        invFun := fun s ↦ match s with
          | Sum.inl p => p.1
          | Sum.inr (Sum.inl p) => (p.1.2, p.1.1)
          | Sum.inr (Sum.inr i) => (i, i)
        left_inv := fun ⟨i, j⟩ ↦ by
          dsimp only
          by_cases h1 : i < j
          · simp [h1]
          · by_cases h2 : j < i
            · simp [h1, h2]
            · have heq : i = j := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1); subst heq; simp
        right_inv := fun s ↦ by
          rcases s with ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩ | i <;> simp [*, lt_asymm] }
    have hc := Fintype.card_congr splitAll
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum] at hc; omega
  rw [← eSym.finrank_eq, Module.finrank_pi, ← eSkew.finrank_eq, Module.finrank_pi]
  change 2 * Fintype.card P_le = m * (m + 1) ∧ 2 * Fintype.card P_lt = m * (m - 1)
  have hmul_succ : m * (m + 1) = m * m + m := by ring
  dsimp only [m] at hle_eq hprod_eq hmul_succ ⊢
  refine ⟨by omega, ?_⟩
  rcases hm : Fintype.card ι with _ | k
  · simp [hm] at hprod_eq
    simp [hprod_eq]
  · have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
    simp only [hm, Nat.add_sub_cancel] at hprod_eq ⊢; omega

private lemma finrank_symMatSubspace_ker_of_diag_surj (ι : Type*) [Fintype ι] [DecidableEq ι]
    (K : Submodule ℝ (ι × ι → ℝ)) (hK : K ≤ symMatSubspace ι)
    (f : symMatSubspace ι →ₗ[ℝ] (ι → ℝ))
    (hker : LinearMap.ker f = K.comap (symMatSubspace ι).subtype)
    (hdiag : ∀ d : ι → ℝ, f ⟨fun x ↦ if x.1 = x.2 then d x.1 else 0, fun p q ↦ by
      by_cases hpq : p = q <;> simp [hpq, eq_comm]⟩ = d) :
    2 * Module.finrank ℝ K = Fintype.card ι * (Fintype.card ι - 1) := by
  have hker_fin := finrank_ker_subtype_eq f K hK hker
  have hrange : LinearMap.range f = ⊤ := by rw [eq_top_iff]; intro d _; exact ⟨_, hdiag d⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker_fin, finrank_top, Module.finrank_pi] at hrn
  have hsym := (finrank_symMatSubspace_and_skewMatSubspace ι).1
  have hsub : Fintype.card ι * (Fintype.card ι + 1) =
      Fintype.card ι * (Fintype.card ι - 1) + 2 * Fintype.card ι := by
    cases h : Fintype.card ι with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring
  omega

/-- Twice the dimension of `symZeroDiagSubspace ι` equals `card ι * (card ι - 1)`. -/
theorem finrank_symZeroDiagSubspace (ι : Type*) [Fintype ι] :
    2 * Module.finrank ℝ (symZeroDiagSubspace ι) = Fintype.card ι * (Fintype.card ι - 1) := by
  classical
  exact finrank_symMatSubspace_ker_of_diag_surj ι (symZeroDiagSubspace ι) (fun _ hx ↦ hx.1)
    { toFun := fun X p ↦ X.1 (p, p), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (Submodule.ext fun X ↦ ⟨fun h ↦ ⟨X.2, congrFun h⟩, fun h ↦ funext h.2⟩)
    (fun d ↦ funext fun p ↦ by simp)

/-- Subspace of symmetric `ι × ι` real matrices whose rows sum to `0`. -/
@[expose] def symZeroRowSumSubspace (ι : Type*) [Fintype ι] : Submodule ℝ (ι × ι → ℝ) where
  carrier := {X | (∀ p q : ι, X (p, q) = X (q, p)) ∧ ∀ p : ι, ∑ q : ι, X (p, q) = 0}
  add_mem' {X Y} hx hy := ⟨fun p q ↦ by simp [hx.1 p q, hy.1 p q], fun p ↦ by
    change ∑ q : ι, (X (p, q) + Y (p, q)) = 0
    rw [Finset.sum_add_distrib, hx.2 p, hy.2 p, add_zero]⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ ↦ by simp⟩
  smul_mem' c {X} hx := ⟨fun p q ↦ by simp [hx.1 p q], fun p ↦ by
    change ∑ q : ι, c * X (p, q) = 0; rw [← Finset.mul_sum, hx.2 p, mul_zero]⟩

/-- Subspace of skew-symmetric `ι × ι` real matrices whose rows sum to `0`. -/
@[expose] def skewZeroRowSumSubspace (ι : Type*) [Fintype ι] : Submodule ℝ (ι × ι → ℝ) where
  carrier := {X | (∀ p q : ι, X (p, q) = -X (q, p)) ∧ ∀ p : ι, ∑ q : ι, X (p, q) = 0}
  add_mem' {X Y} hx hy := ⟨fun p q ↦ by simp [hx.1 p q, hy.1 p q]; ring, fun p ↦ by
    change ∑ q : ι, (X (p, q) + Y (p, q)) = 0
    rw [Finset.sum_add_distrib, hx.2 p, hy.2 p, add_zero]⟩
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  smul_mem' c {X} hx := ⟨fun p q ↦ by simp [hx.1 p q], fun p ↦ by
    change ∑ q : ι, c * X (p, q) = 0; rw [← Finset.mul_sum, hx.2 p, mul_zero]⟩

/-- Subspace of symmetric zero-diagonal `ι × ι` real matrices whose rows sum to `0`. -/
@[expose] def symZDZeroRowSumSubspace (ι : Type*) [Fintype ι] : Submodule ℝ (ι × ι → ℝ) where
  carrier := {X | (∀ p q : ι, X (p, q) = X (q, p)) ∧ (∀ p : ι, X (p, p) = 0) ∧
    ∀ p : ι, ∑ q : ι, X (p, q) = 0}
  add_mem' {X Y} hx hy := ⟨fun p q ↦ by simp [hx.1 p q, hy.1 p q],
    fun p ↦ by simp [hx.2.1 p, hy.2.1 p], fun p ↦ by
      change ∑ q : ι, (X (p, q) + Y (p, q)) = 0
      rw [Finset.sum_add_distrib, hx.2.2 p, hy.2.2 p, add_zero]⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ by simp⟩
  smul_mem' c {X} hx := ⟨fun p q ↦ by simp [hx.1 p q], fun p ↦ by simp [hx.2.1 p], fun p ↦ by
    change ∑ q : ι, c * X (p, q) = 0; rw [← Finset.mul_sum, hx.2.2 p, mul_zero]⟩

/-- Twice the dimension of `symZeroRowSumSubspace ι` equals `card ι * (card ι - 1)`. -/
theorem finrank_symZeroRowSumSubspace (ι : Type*) [Fintype ι] :
    2 * Module.finrank ℝ (symZeroRowSumSubspace ι) = Fintype.card ι * (Fintype.card ι - 1) := by
  classical
  exact finrank_symMatSubspace_ker_of_diag_surj ι (symZeroRowSumSubspace ι) (fun _ hx ↦ hx.1)
    { toFun := fun X p ↦ ∑ q : ι, X.1 (p, q),
      map_add' := fun _ _ ↦ funext fun _ ↦ Finset.sum_add_distrib,
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [Finset.mul_sum] }
    (Submodule.ext fun X ↦ ⟨fun h ↦ ⟨X.2, congrFun h⟩, fun h ↦ funext h.2⟩)
    (fun d ↦ funext fun p ↦ by simp)

/-- For any finite nonempty index type `ι`, twice the dimension of `skewZeroRowSumSubspace ι`
equals `(card ι - 1) * (card ι - 2)`. -/
theorem finrank_skewZeroRowSumSubspace (ι : Type*) [Fintype ι] [Nonempty ι] :
    2 * Module.finrank ℝ (skewZeroRowSumSubspace ι) =
      (Fintype.card ι - 1) * (Fintype.card ι - 2) := by
  classical
  let rowLin : skewMatSubspace ι →ₗ[ℝ] zeroSumVecSubspace ι :=
    { toFun := fun X ↦ ⟨fun p ↦ ∑ q : ι, X.1 (p, q), by
        change ∑ p : ι, ∑ q : ι, X.1 (p, q) = 0
        have hswap : ∑ p : ι, ∑ q : ι, X.1 (p, q) = ∑ q : ι, ∑ p : ι, X.1 (p, q) := Finset.sum_comm
        have hneg : ∑ q : ι, ∑ p : ι, X.1 (p, q) = -(∑ p : ι, ∑ q : ι, X.1 (p, q)) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun p _ ↦ X.2 p q
        linarith⟩
      map_add' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ Finset.sum_add_distrib
      map_smul' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by simp [Finset.mul_sum] }
  have hker_fin := finrank_ker_subtype_eq rowLin (skewZeroRowSumSubspace ι) (fun _ hx ↦ hx.1)
    (Submodule.ext fun X ↦
      ⟨fun h ↦ ⟨X.2, fun p ↦ congrFun (congrArg Subtype.val h) p⟩,
       fun h ↦ Subtype.ext (funext h.2)⟩)
  have hrange : LinearMap.range rowLin = ⊤ := by
    rw [eq_top_iff]; intro ⟨y, hy⟩ _; obtain ⟨p₀⟩ := ‹Nonempty ι›
    refine ⟨⟨fun x ↦ (if x.1 = p₀ then -y x.2 else 0) + (if x.2 = p₀ then y x.1 else 0),
      fun p q ↦ by dsimp only; by_cases hp : p = p₀ <;> by_cases hq : q = p₀ <;> simp [hp, hq]⟩, ?_⟩
    apply Subtype.ext; ext p
    simp only [rowLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_add_distrib]
    by_cases hp : p = p₀
    · subst hp; simp only [↓reduceIte, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      change -(∑ x : ι, y x) + y p = y p; rw [hy]; ring
    · simp only [hp, ↓reduceIte, Finset.sum_const_zero, zero_add, Finset.sum_ite_eq',
        Finset.mem_univ]
  have hrn := LinearMap.finrank_range_add_finrank_ker rowLin
  rw [hrange, hker_fin, finrank_top] at hrn
  have hz := finrank_zeroSumVecSubspace ι
  have hskew := (finrank_symMatSubspace_and_skewMatSubspace ι).2
  have hsub : Fintype.card ι * (Fintype.card ι - 1) =
      (Fintype.card ι - 1) * (Fintype.card ι - 2) + 2 * (Fintype.card ι - 1) := by
    rcases hn : Fintype.card ι with _ | _ | k
    · simp
    · simp
    · rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]; ring
  omega

/-- When `3 ≤ Fintype.card ι`, twice the dimension of `symZDZeroRowSumSubspace ι` equals
`card ι * (card ι - 3)`. -/
theorem finrank_symZDZeroRowSumSubspace (ι : Type*) [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) :
    2 * Module.finrank ℝ (symZDZeroRowSumSubspace ι) =
      Fintype.card ι * (Fintype.card ι - 3) := by
  classical
  let rowLin : symZeroDiagSubspace ι →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun X p ↦ ∑ q : ι, X.1 (p, q),
      map_add' := fun _ _ ↦ funext fun _ ↦ Finset.sum_add_distrib,
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [Finset.mul_sum] }
  have hker_fin := finrank_ker_subtype_eq rowLin (symZDZeroRowSumSubspace ι)
    (fun _ hx ↦ ⟨hx.1, hx.2.1⟩)
    (Submodule.ext fun X ↦ ⟨fun h ↦ ⟨X.2.1, X.2.2, congrFun h⟩, fun h ↦ funext h.2.2⟩)
  have hrange : LinearMap.range rowLin = ⊤ := by
    rw [eq_top_iff]; intro d _
    suffices hbasis : ∀ i : ι, Pi.single i (1 : ℝ) ∈ LinearMap.range rowLin by
      have hd : d = ∑ i : ι, d i • Pi.single i (1 : ℝ) := by
        ext p; simp [Finset.sum_apply, Pi.single_apply]
      rw [hd]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (d i) (hbasis i)
    intro i
    have hcard_erase1 : 1 < (Finset.univ.erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega
    obtain ⟨j, hj_mem⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase i).card)
    have hji : j ≠ i := (Finset.mem_erase.mp hj_mem).1
    obtain ⟨k, hk_mem⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hj_mem]; omega : 0 < ((Finset.univ.erase i).erase j).card)
    have hkj : k ≠ j := (Finset.mem_erase.mp hk_mem).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk_mem).2).1
    let ePair : ι → ι → ι × ι → ℝ := fun a b x ↦
      if (x.1 = a ∧ x.2 = b) ∨ (x.1 = b ∧ x.2 = a) then 1 else 0
    refine ⟨⟨fun x ↦ (1 / 2 : ℝ) * (ePair i j x + ePair i k x - ePair j k x),
      fun p q ↦ by simp [ePair, and_comm, or_comm],
      fun p ↦ by
        by_cases hpi : p = i <;> by_cases hpj : p = j <;> by_cases hpk : p = k <;>
          simp [ePair, hpi, hpj, hpk, hji, hji.symm, hki, hki.symm, hkj, hkj.symm]⟩, ?_⟩
    ext p; simp only [rowLin, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsumPair : ∀ a b : ι, a ≠ b → ∑ q : ι, ePair a b (p, q) =
        (if p = a then 1 else 0) + (if p = b then 1 else 0) := fun a b hab ↦ by
      by_cases hpa : p = a
      · subst hpa; simp [ePair, hab, Finset.sum_ite_eq']
      · by_cases hpb : p = b
        · subst hpb; simp [ePair, hab.symm, Finset.sum_ite_eq']
        · simp [ePair, hpa, hpb]
    rw [hsumPair i j hji.symm, hsumPair i k hki.symm, hsumPair j k hkj.symm]
    by_cases hpi : p = i; · subst hpi; simp [hji.symm, hki.symm]; ring
    · by_cases hpj : p = j; · subst hpj; simp [hji, hkj.symm]
      · by_cases hpk : p = k; · subst hpk; simp [hki, hkj]
        · simp [hpi, hpj, hpk]
  have hrn := LinearMap.finrank_range_add_finrank_ker rowLin
  rw [hrange, hker_fin, finrank_top, Module.finrank_pi] at hrn
  have hzd := finrank_symZeroDiagSubspace ι
  have hsub : Fintype.card ι * (Fintype.card ι - 1) =
      Fintype.card ι * (Fintype.card ι - 3) + 2 * Fintype.card ι := by
    rcases hn : Fintype.card ι with _ | _ | _ | k
    · omega
    · omega
    · omega
    · rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 3 = k by omega]; ring
  omega

/-- Multiplying a nonzero real polynomial `p` by `(X - C r) ^ k` adjoins `k` copies of `r` to
`p.roots`. -/
theorem roots_mul_X_sub_C_pow (p : ℝ[X]) (hp : p ≠ 0) (r : ℝ) (k : ℕ) :
    (p * (Polynomial.X - Polynomial.C r) ^ k).roots = p.roots + Multiset.replicate k r := by
  rw [Polynomial.roots_mul (mul_ne_zero hp ((Polynomial.monic_X_sub_C r).pow k).ne_zero),
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

/-- Root multiset of a five-factor product of linear powers over `ℝ`. -/
theorem roots_five_factor_poly (a b c d e : ℝ) (n1 n2 n3 n4 n5 : ℕ) :
    ((Polynomial.X - Polynomial.C a) ^ n1 * (Polynomial.X - Polynomial.C b) ^ n2 *
      (Polynomial.X - Polynomial.C c) ^ n3 * (Polynomial.X - Polynomial.C d) ^ n4 *
      (Polynomial.X - Polynomial.C e) ^ n5).roots =
      Multiset.replicate n1 a + Multiset.replicate n2 b + Multiset.replicate n3 c +
        Multiset.replicate n4 d + Multiset.replicate n5 e := by
  have hne : ∀ (r : ℝ) (k : ℕ), (Polynomial.X - Polynomial.C r) ^ k ≠ 0 :=
    fun r k ↦ ((Polynomial.monic_X_sub_C r).pow k).ne_zero
  rw [roots_mul_X_sub_C_pow _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (hne a n1) (hne b n2))
      (hne c n3)) (hne d n4)),
    roots_mul_X_sub_C_pow _ (mul_ne_zero (mul_ne_zero (hne a n1) (hne b n2)) (hne c n3)),
    roots_mul_X_sub_C_pow _ (mul_ne_zero (hne a n1) (hne b n2)),
    roots_mul_X_sub_C_pow _ (hne a n1),
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

end SubspaceCharpolyHelpers

end

end Papers.arxiv_2312_09934
