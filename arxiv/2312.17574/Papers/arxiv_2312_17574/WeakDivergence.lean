module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr A. Borodin, Eva Kopecká, "Convergence
   of remote projections onto convex sets", arXiv:2312.17574, https://arxiv.org/abs/2312.17574.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17574.WeakConvergence

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Papers.arxiv_2312_17574.LemmaA
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Example 3: Weak Divergence of Remote Projections (Section 3)

This module formalizes Example 3 (`\label{weak_div}`, `main.tex:692-840`) from Borodin and
Kopecká (*Convergence of remote projections onto convex sets*, `arXiv:2312.17574`), including the
formal disproof of the literal `liminf t_n > 0` wording and the sharp repair with
`limsup t_n ≥ 1/2 > 0`, using Lemma A from `Papers.«arxiv-2312.17574».LemmaA`.

## Main declarations

* `Papers.«arxiv-2312.17574».example_weak_div_literal_liminf_false`,
  `Papers.«arxiv-2312.17574».example_weak_div_literal_filter_liminf_false`: disproof of the
  literal `liminf_{n → ∞} t_n > 0` statement in Example 3 (which contradicts Theorem 2).
* `Papers.«arxiv-2312.17574».example_weak_div_standing_nonvacuous`: non-vacuity witness showing
  the infinite-dimensional real Hilbert space standing hypothesis is inhabited (`ℓ²(ℕ)`).
* `Papers.«arxiv-2312.17574».example_weak_div_repaired`: sharp repaired Example 3 constructing a
  weakly divergent remote projection sequence with `limsup_{n → ∞} t_n ≥ 1 / 2 > 0` and
  `∑ t_n^2 = ∞` in every infinite-dimensional real Hilbert space.
-/

public section
noncomputable section

namespace Papers.arxiv_2312_17574

open Filter Set
open scoped InnerProductSpace Topology

/-! ### 1. Disproof of Literal Example 3 and Non-Vacuity Witness -/

section LiteralExample3Disproof

/-- **Disproof of the literal `liminf_{n → ∞} t_n > 0` statement of Example 3** (`\label{weak_div}`,
`main.tex:692-696`): any sequence of remote projections with `∃ δ > 0, ∃ N, ∀ n ≥ N, δ < t n`
satisfies the bounded-gap hypothesis of Theorem 2 (`K = N`) and therefore converges weakly. -/
theorem example_weak_div_literal_liminf_false
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    ¬ ∃ (C : ℕ → Set H) (t : ℕ → ℝ) (x₀ : H) (x : ℕ → H) (α : ℕ → ℕ),
      (∀ n, IsClosed (C n) ∧ Convex ℝ (C n)) ∧
      (⋂ n, C n).Nonempty ∧
      (∀ n, t n ∈ Set.Icc (0 : ℝ) 1) ∧
      IsRemoteProjectionSeq C t x₀ x α ∧
      (∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, δ < t n) ∧
      ¬ ∃ w : H, TendstoWeakly x w := by
  rintro ⟨C, t, x₀, x, α, hC, hinter, ht, hrem, ⟨δ, hδ, N, hN⟩, hnot⟩
  have hwin : ∃ δ' > 0, ∃ K : ℕ, ∀ n : ℕ, ∃ k ∈ Finset.Icc n (n + K), δ' < t k := by
    refine ⟨δ, hδ, N, fun n ↦ ?_⟩
    rcases le_or_gt N n with hle | hlt
    · exact ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right n N⟩, hN n hle⟩
    · exact ⟨N, Finset.mem_Icc.mpr ⟨hlt.le, by omega⟩, hN N le_rfl⟩
  obtain ⟨w, _, hw⟩ := theorem2 (fun n ↦ (hC n).1) (fun n ↦ (hC n).2) hinter ht hwin hrem
  exact hnot ⟨w, hw⟩

/-- `Filter.liminf` formulation of `example_weak_div_literal_liminf_false`: in any real Hilbert
space `H`, `0 < Filter.liminf t atTop` with `t n ∈ [0, 1]` forces weak convergence. -/
theorem example_weak_div_literal_filter_liminf_false
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    ¬ ∃ (C : ℕ → Set H) (t : ℕ → ℝ) (x₀ : H) (x : ℕ → H) (α : ℕ → ℕ),
      (∀ n, IsClosed (C n) ∧ Convex ℝ (C n)) ∧
      (⋂ n, C n).Nonempty ∧
      (∀ n, t n ∈ Set.Icc (0 : ℝ) 1) ∧
      IsRemoteProjectionSeq C t x₀ x α ∧
      0 < Filter.liminf t atTop ∧
      ¬ ∃ w : H, TendstoWeakly x w := by
  rintro ⟨C, t, x₀, x, α, hC, hinter, ht, hrem, hliminf, hnot⟩
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop t :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ (ht n).1)⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_lt_of_lt_liminf (half_lt_self hliminf) hbdd_below)
  exact example_weak_div_literal_liminf_false
    ⟨C, t, x₀, x, α, hC, hinter, ht, hrem,
      ⟨Filter.liminf t atTop / 2, half_pos hliminf, N, hN⟩, hnot⟩

/-- Non-vacuity witness for the standing hypothesis of Example 3 (`¬ FiniteDimensional ℝ H`):
the real sequence Hilbert space `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2` is an infinite-dimensional
real Hilbert space. -/
theorem example_weak_div_standing_nonvacuous :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
      ¬ FiniteDimensional ℝ H := by
  refine ⟨lp (fun _ : ℕ ↦ ℝ) 2, inferInstance, inferInstance, inferInstance, ?_⟩
  intro hfin
  let d := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  let f : Fin (d + 1) → lp (fun _ : ℕ ↦ ℝ) 2 := fun i ↦ lp.single 2 i.1 (1 : ℝ)
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have heval := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x i.1) hg
    simp only [lp.coeFn_zero, Pi.zero_apply] at heval
    have hsum_eval : ∀ (s : Finset (Fin (d + 1))),
        (∑ j ∈ s, g j • f j) i.1 = ∑ j ∈ s, g j * (f j i.1) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul, ih]
    rw [hsum_eval] at heval
    have hterm : ∀ j ∈ Finset.univ, g j * (f j i.1) = if j = i then g i else 0 := fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simp [f, lp.single_apply]
      · have hne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
        simp [f, hji, lp.single_apply, Ne.symm hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at heval
    simpa using heval
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard; omega

end LiteralExample3Disproof

/-! ### 2. Sharp Repaired Example 3 (`\label{weak_div}`, `main.tex:692-840`) -/

section RepairedExample3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- If `z ∈ Mᗮ`, then `M.starProjection z = 0`. -/
private lemma starProjection_eq_zero_of_mem_orthogonal (M : Submodule ℝ H)
    [M.HasOrthogonalProjection] {z : H} (hz : z ∈ Mᗮ) :
    M.starProjection z = 0 := by
  have hmemM : M.starProjection z ∈ M := Submodule.starProjection_apply_mem M z
  have hmemO : M.starProjection z ∈ Mᗮ := by
    have hdecomp := Submodule.starProjection_add_starProjection_orthogonal (K := M) z
    have heq : M.starProjection z = z - Mᗮ.starProjection z := eq_sub_of_add_eq hdecomp
    rw [heq]; exact Mᗮ.sub_mem hz (Submodule.starProjection_apply_mem Mᗮ z)
  have h0 : ⟪M.starProjection z, M.starProjection z⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal M _).mp hmemO _ hmemM
  exact inner_self_eq_zero.mp h0

/-- Every infinite-dimensional real Hilbert space contains an orthonormal sequence `ℕ → H`. -/
private lemma exists_orthonormal_nat_of_not_finiteDimensional (hinf : ¬ FiniteDimensional ℝ H) :
    ∃ seq : ℕ → H, (∀ n, ‖seq n‖ = 1) ∧ ∀ i j, i ≠ j → ⟪seq i, seq j⟫_ℝ = 0 := by
  have hstep : ∀ (n : ℕ) (prev : Fin n → H),
      ∃ w : H, ‖w‖ = 1 ∧ ∀ i : Fin n, ⟪prev i, w⟫_ℝ = 0 := fun n prev ↦ by
    let M : Submodule ℝ H := Submodule.span ℝ (Set.range prev)
    have : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have : M.HasOrthogonalProjection :=
      Submodule.hasOrthogonalProjection_iff_isClosed.mpr (Submodule.isClosed_of_finiteDimensional M)
    have hMne : M ≠ ⊤ := fun htop ↦ hinf <|
      Module.Finite.equiv (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq ⊤ M htop.symm)).symm
    have horth_ne : Mᗮ ≠ ⊥ := fun hbot ↦ hMne <| by
      have := Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := M)
      rwa [hbot, sup_bot_eq] at this
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ hvn.ne'], fun i ↦ ?_⟩
    rw [inner_smul_right,
      (Submodule.mem_orthogonal M v).mp hv_mem (prev i) (Submodule.subset_span ⟨i, rfl⟩), mul_zero]
  let build : ∀ n : ℕ, {f : Fin n → H // (∀ i, ‖f i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0} :=
    Nat.rec ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩ fun n prev ↦ by
      let w := (hstep n prev.1).choose
      have hw := (hstep n prev.1).choose_spec
      refine ⟨Fin.snoc prev.1 w, fun i ↦ ?_, fun i j ↦ ?_⟩
      · exact Fin.lastCases (by simpa using hw.1) (fun k ↦ by simpa using prev.2.1 k) i
      · refine Fin.lastCases ?_ (fun k ↦ ?_) i
        · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun l _ ↦ ?_) j
          simp only [Fin.snoc_last, Fin.snoc_castSucc]; rw [real_inner_comm]; exact hw.2 l
        · refine Fin.lastCases (fun _ ↦ ?_) (fun l h ↦ ?_) j
          · simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact hw.2 k
          · simp only [Fin.snoc_castSucc]
            exact prev.2.2 k l (fun hkl ↦ h (congrArg Fin.castSucc hkl))
  have hbuild_compat : ∀ (m n : ℕ) (hmn : m ≤ n) (i : Fin m),
      (build n).1 ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ = (build m).1 i := by
    intro m n hmn i
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ k hle ih =>
      have hcast : (build (k + 1)).1 ⟨i.1, Nat.lt_succ_of_lt (lt_of_lt_of_le i.2 hle)⟩ =
          (build k).1 ⟨i.1, lt_of_lt_of_le i.2 hle⟩ := by
        change Fin.snoc (α := fun _ ↦ H) (build k).1 (hstep k (build k).1).choose
          (Fin.castSucc ⟨i.1, lt_of_lt_of_le i.2 hle⟩) = _
        exact Fin.snoc_castSucc (α := fun _ ↦ H) _ _ _
      exact hcast.trans ih
  let seq : ℕ → H := fun n ↦ (build (n + 1)).1 ⟨n, Nat.lt_succ_self n⟩
  refine ⟨seq, fun n ↦ (build (n + 1)).2.1 ⟨n, Nat.lt_succ_self n⟩, fun i j hij ↦ ?_⟩
  let N := max i j + 1
  dsimp only [seq]
  rw [(hbuild_compat (i + 1) N (by omega) ⟨i, Nat.lt_succ_self i⟩).symm,
    (hbuild_compat (j + 1) N (by omega) ⟨j, Nat.lt_succ_self j⟩).symm]
  exact (build N).2.2 ⟨i, by omega⟩ ⟨j, by omega⟩ (fun h ↦ hij (congrArg Fin.val h))

/-- Orthogonal cylinder extension: for a closed subspace `M` with orthogonal projection and closed
convex `K ⊆ M`, the cylinder `K_ext = {z | M.starProjection z ∈ K}` is closed convex and satisfies
`P_{K_ext} z = P_K (M.starProjection z) + Mᗮ.starProjection z`. -/
private lemma convexProjection_cylinder {M : Submodule ℝ H} [M.HasOrthogonalProjection]
    {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K)
    (hKM : K ⊆ (M : Set H)) :
    let K_ext : Set H := {z : H | M.starProjection z ∈ K}
    IsClosed K_ext ∧ Convex ℝ K_ext ∧ K_ext.Nonempty ∧
      (∀ z : H, convexProjection K_ext z =
        convexProjection K (M.starProjection z) + Mᗮ.starProjection z) ∧
      (∀ z : H, Metric.infDist z K_ext = Metric.infDist (M.starProjection z) K) := by
  let K_ext : Set H := {z : H | M.starProjection z ∈ K}
  have hcl : IsClosed K_ext := hKcl.preimage M.starProjection.continuous
  have hconv : Convex ℝ K_ext := hKconv.linear_preimage M.starProjection.toLinearMap
  have hne : K_ext.Nonempty := by
    obtain ⟨x, hx⟩ := hKne
    exact ⟨x, by
      change M.starProjection x ∈ K
      rwa [Submodule.starProjection_eq_self_iff.mpr (hKM hx)]⟩
  have hproj : ∀ z : H, convexProjection K_ext z =
      convexProjection K (M.starProjection z) + Mᗮ.starProjection z := fun z ↦ by
    rw [convexProjection_eq_iff_inner_le_zero hne hcl hconv]
    set q := convexProjection K (M.starProjection z)
    have hqK : q ∈ K := convexProjection_mem hKne hKcl hKconv (M.starProjection z)
    have hqM : q ∈ M := hKM hqK
    refine ⟨?_, fun w hw ↦ ?_⟩
    · change M.starProjection (q + Mᗮ.starProjection z) ∈ K
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr hqM,
        starProjection_eq_zero_of_mem_orthogonal M (Submodule.starProjection_apply_mem Mᗮ z),
        add_zero]
      exact hqK
    · have hzm : z - (q + Mᗮ.starProjection z) = M.starProjection z - q := by
        have hd := Submodule.starProjection_add_starProjection_orthogonal (K := M) z
        calc z - (q + Mᗮ.starProjection z)
            = (M.starProjection z + Mᗮ.starProjection z) - (q + Mᗮ.starProjection z) := by rw [hd]
          _ = M.starProjection z - q := by abel
      have hw_split : w - (q + Mᗮ.starProjection z) =
          (M.starProjection w - q) + (Mᗮ.starProjection w - Mᗮ.starProjection z) := by
        have hd := Submodule.starProjection_add_starProjection_orthogonal (K := M) w
        calc w - (q + Mᗮ.starProjection z)
            = (M.starProjection w + Mᗮ.starProjection w) - (q + Mᗮ.starProjection z) := by rw [hd]
          _ = (M.starProjection w - q) + (Mᗮ.starProjection w - Mᗮ.starProjection z) := by abel
      have horth0 : ⟪M.starProjection z - q, Mᗮ.starProjection w - Mᗮ.starProjection z⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal M _).mp
          (Mᗮ.sub_mem (Submodule.starProjection_apply_mem Mᗮ w)
            (Submodule.starProjection_apply_mem Mᗮ z))
          _ (M.sub_mem (Submodule.starProjection_apply_mem M z) hqM)
      rw [hzm, hw_split, inner_add_right, horth0, add_zero]
      exact convexProjection_inner_le_zero hKne hKcl hKconv (M.starProjection z) hw
  have hdist : ∀ z : H, Metric.infDist z K_ext = Metric.infDist (M.starProjection z) K := fun z ↦ by
    rw [infDist_eq_norm_sub_convexProjection hne hcl hconv,
      infDist_eq_norm_sub_convexProjection hKne hKcl hKconv, hproj z]
    congr 1
    have hd := Submodule.starProjection_add_starProjection_orthogonal (K := M) z
    calc z - (convexProjection K (M.starProjection z) + Mᗮ.starProjection z)
        = (M.starProjection z + Mᗮ.starProjection z) -
          (convexProjection K (M.starProjection z) + Mᗮ.starProjection z) := by rw [hd]
      _ = M.starProjection z - convexProjection K (M.starProjection z) := by abel
  exact ⟨hcl, hconv, hne, hproj, hdist⟩

/-- Alternating projections between `D = vᗮ` and the cylinder `K_ext = {z | M.starProjection z ∈ K}`
coincide on `a` with alternating projections between `span{a, b}` and `K`. -/
private lemma iterate_altProj_cylinder_eq {a b v : H}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hv : ‖v‖ = 1)
    (hab : ⟪a, b⟫_ℝ = 0) (hav : ⟪a, v⟫_ℝ = 0) (hbv : ⟪b, v⟫_ℝ = 0)
    [(Submodule.span ℝ ({a, b, v} : Set H)).HasOrthogonalProjection]
    {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K)
    (hKM : K ⊆ (Submodule.span ℝ ({a, b, v} : Set H) : Set H))
    (m : ℕ) :
    (convexProjection (((ℝ ∙ v)ᗮ : Submodule ℝ H) : Set H) ∘
      convexProjection {z : H | (Submodule.span ℝ ({a, b, v} : Set H)).starProjection z ∈ K})^[m]
        a =
      (convexProjection (Submodule.span ℝ ({a, b} : Set H) : Set H) ∘
        convexProjection K)^[m] a := by
  let M : Submodule ℝ H := Submodule.span ℝ ({a, b, v} : Set H)
  let K_ext : Set H := {z : H | M.starProjection z ∈ K}
  let D : Set H := (((ℝ ∙ v)ᗮ : Submodule ℝ H) : Set H)
  let Dsub : Submodule ℝ H := Submodule.span ℝ ({a, b} : Set H)
  have : FiniteDimensional ℝ Dsub := FiniteDimensional.span_of_finite ℝ (by simp)
  let D_ab : Set H := (Dsub : Set H)
  have hcyl := convexProjection_cylinder (M := M) hKne hKcl hKconv hKM
  have hDcl : IsClosed D := Submodule.isClosed_orthogonal _
  have hDne : D.Nonempty := ⟨0, Submodule.zero_mem _⟩
  have hDab_cl : IsClosed D_ab := Submodule.isClosed_of_finiteDimensional Dsub
  have hDab_ne : D_ab.Nonempty := ⟨0, Dsub.zero_mem⟩
  have hPD_eq : ∀ z ∈ M, convexProjection D z = convexProjection D_ab z := by
    intro z hz
    have hcoeff : z = ⟪a, z⟫_ℝ • a + ⟪b, z⟫_ℝ • b + ⟪v, z⟫_ℝ • v := by
      rcases Submodule.mem_span_insert.mp hz with ⟨c₁, y₁, hy₁, rfl⟩
      rcases Submodule.mem_span_insert.mp hy₁ with ⟨c₂, y₂, hy₂, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy₂ with ⟨c₃, rfl⟩
      have ha2 : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
      have hb2 : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
      have hv2 : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
      have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm, hab]
      have hva : ⟪v, a⟫_ℝ = 0 := by rw [real_inner_comm, hav]
      have hvb : ⟪v, b⟫_ℝ = 0 := by rw [real_inner_comm, hbv]
      have h1 : ⟪a, c₁ • a + (c₂ • b + c₃ • v)⟫_ℝ = c₁ := by
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, ha2, hab, hav]; ring
      have h2 : ⟪b, c₁ • a + (c₂ • b + c₃ • v)⟫_ℝ = c₂ := by
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, hba, hb2, hbv]; ring
      have h3 : ⟪v, c₁ • a + (c₂ • b + c₃ • v)⟫_ℝ = c₃ := by
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, hva, hvb, hv2]; ring
      rw [h1, h2, h3]; abel
    set q := ⟪a, z⟫_ℝ • a + ⟪b, z⟫_ℝ • b
    have hq_ab : q ∈ D_ab := Dsub.add_mem (Dsub.smul_mem _ (Submodule.subset_span (by simp)))
      (Dsub.smul_mem _ (Submodule.subset_span (by simp)))
    have hq_D : q ∈ D := by
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      dsimp only [q]
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm a v, hav,
        real_inner_comm b v, hbv]; ring
    have hdiff : z - q = ⟪v, z⟫_ℝ • v := sub_eq_of_eq_add' hcoeff
    have h1 : convexProjection D z = q := by
      rw [convexProjection_eq_iff_inner_le_zero hDne hDcl (Submodule.convex _)]
      refine ⟨hq_D, fun w hw ↦ ?_⟩
      rw [hdiff, inner_smul_left, inner_sub_right,
        (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hw,
        (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hq_D, sub_self, mul_zero]
    have h2 : convexProjection D_ab z = q := by
      rw [convexProjection_eq_iff_inner_le_zero hDab_ne hDab_cl Dsub.convex]
      refine ⟨hq_ab, fun w hw ↦ ?_⟩
      have hv_ab : ∀ u ∈ Dsub, ⟪v, u⟫_ℝ = 0 := fun u hu ↦
        Submodule.span_induction (p := fun u _ ↦ ⟪v, u⟫_ℝ = 0)
          (fun u hu ↦ by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
            rcases hu with rfl | rfl
            · rw [real_inner_comm, hav]
            · rw [real_inner_comm, hbv])
          (inner_zero_right _)
          (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_right, h1, h2, add_zero])
          (fun _ _ _ h1 ↦ by rw [inner_smul_right, h1, mul_zero]) hu
      rw [hdiff, inner_smul_left, inner_sub_right, hv_ab w hw, hv_ab q hq_ab, sub_self, mul_zero]
    rw [h1, h2]
  have hmem_M : ∀ k, (convexProjection D_ab ∘ convexProjection K)^[k] a ∈ M := fun k ↦ by
    induction k with
    | zero => exact Submodule.subset_span (by simp)
    | succ k _ =>
      rw [Function.iterate_succ_apply']
      exact (Submodule.span_mono fun x hx ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
        (convexProjection_mem hDab_ne hDab_cl Dsub.convex _)
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    set z := (convexProjection D_ab ∘ convexProjection K)^[m] a
    have hzM : z ∈ M := hmem_M m
    have hPK : convexProjection K_ext z = convexProjection K z := by
      rw [hcyl.2.2.2.1 z, Submodule.starProjection_eq_self_iff.mpr hzM]
      have hd := Submodule.starProjection_add_starProjection_orthogonal (K := M) z
      rw [Submodule.starProjection_eq_self_iff.mpr hzM] at hd
      have horth0 : Mᗮ.starProjection z = 0 :=
        add_left_cancel (show z + Mᗮ.starProjection z = z + 0 by simpa using hd)
      rw [horth0, add_zero]
    rw [Function.comp_apply, Function.comp_apply, hPK]
    exact hPD_eq _ (hKM (convexProjection_mem hKne hKcl hKconv z))

/-- Nonexpansiveness of iterated alternating projections. -/
private lemma iterate_altProj_norm_sub_le {K D : Set H}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K)
    (hDne : D.Nonempty) (hDcl : IsClosed D) (hDconv : Convex ℝ D)
    (m : ℕ) (x y : H) :
    ‖(convexProjection D ∘ convexProjection K)^[m] x -
      (convexProjection D ∘ convexProjection K)^[m] y‖ ≤ ‖x - y‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (convexProjection_norm_sub_le hDne hDcl hDconv _ _).trans
      ((convexProjection_norm_sub_le hKne hKcl hKconv _ _).trans ih)

omit [CompleteSpace H] in
/-- If `z` is orthogonal to `a, b, c`, its orthogonal projection onto `span{a, b, c}` is `0`. -/
private lemma starProjection_span3_eq_zero_of_orth {a b c z : H}
    [(Submodule.span ℝ ({a, b, c} : Set H)).HasOrthogonalProjection]
    (haz : ⟪a, z⟫_ℝ = 0) (hbz : ⟪b, z⟫_ℝ = 0) (hcz : ⟪c, z⟫_ℝ = 0) :
    (Submodule.span ℝ ({a, b, c} : Set H)).starProjection z = 0 := by
  refine starProjection_eq_zero_of_mem_orthogonal _
    ((Submodule.mem_orthogonal _ _).mpr fun w hw ↦ ?_)
  refine Submodule.span_induction (p := fun w _ ↦ ⟪w, z⟫_ℝ = 0) ?_ (inner_zero_left _)
    (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_left, h1, h2, add_zero])
    (fun _ _ _ h1 ↦ by rw [inner_smul_left, h1, mul_zero]) hw
  intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · exact haz
  · exact hbz
  · exact hcz

/-- Abstract block-schedule assembly for Example 3. -/
private lemma block_schedule_of_rounds (S : ℕ → Set H) (m_odd m_even : ℕ → ℕ)
    (x₀ : H) (z y_odd y_even : ℕ → H) (γ : ℕ → ℕ) (hz0 : z 0 = x₀)
    (hy_odd : ∀ k, y_odd k =
      (convexProjection (S 0) ∘ convexProjection (S (2 * k + 1)))^[m_odd k] (z k))
    (hy_even : ∀ k, y_even k =
      (convexProjection (S 0) ∘ convexProjection (S (2 * k + 2)))^[m_even k] (y_odd k))
    (hz_succ : ∀ k, z (k + 1) = convexProjection (S (γ k)) (y_even k))
    (hγ_rem : ∀ k, (1 / 2 : ℝ) * (⨆ n : ℕ, Metric.infDist (y_even k) (S n)) ≤
      Metric.infDist (y_even k) (S (γ k))) :
    ∃ (t : ℕ → ℝ) (x : ℕ → H) (α : ℕ → ℕ),
      (∀ n, t n ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ n, t n < 1) ∧ IsRemoteProjectionSeq S t x₀ x α ∧
      (∀ N : ℕ, ∃ n ≥ N, (1 / 2 : ℝ) ≤ t n) ∧
      (∀ k : ℕ, ∃ n₁ ≥ k, x n₁ = y_odd k) ∧ (∀ k : ℕ, ∃ n₂ ≥ k, x n₂ = y_even k) := by
  let L : ℕ → ℕ := fun k ↦ 2 * m_odd k + 2 * m_even k + 1
  let start : ℕ → ℕ := fun k ↦ ∑ j ∈ Finset.range k, L j
  have hstart_succ : ∀ k, start (k + 1) = start k + L k := fun k ↦ Finset.sum_range_succ L k
  have hstart_mono : StrictMono start := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hstart_succ]; dsimp only [L]; omega
  have hex_blk : ∀ n : ℕ, ∃ k : ℕ, n < start (k + 1) := fun n ↦
    ⟨n, lt_of_le_of_lt (hstart_mono.id_le n) (hstart_mono (Nat.lt_succ_self n))⟩
  classical
  let blk : ℕ → ℕ := fun n ↦ Nat.find (hex_blk n)
  have hblk_lt : ∀ n, n < start (blk n + 1) := fun n ↦ Nat.find_spec (hex_blk n)
  have hblk_ge : ∀ n, start (blk n) ≤ n := fun n ↦ by
    rcases Nat.eq_zero_or_pos (blk n) with h0 | hpos
    · rw [h0]; simp [start]
    · have hmin := Nat.find_min (hex_blk n) (Nat.sub_lt hpos Nat.one_pos)
      rw [Nat.sub_add_cancel hpos] at hmin; exact not_lt.mp hmin
  have hblk_eq : ∀ k r, r < L k → blk (start k + r) = k := fun k r hr ↦ by
    have hle : blk (start k + r) ≤ k :=
      Nat.find_min' (hex_blk (start k + r)) (by rw [hstart_succ]; omega)
    have hge : k ≤ blk (start k + r) := by
      by_contra hlt
      have h2 := hstart_mono.monotone (show blk (start k + r) + 1 ≤ k by omega)
      have h3 := hblk_lt (start k + r); omega
    omega
  let α : ℕ → ℕ := fun n ↦
    let k := blk n; let r := n - start k
    if r < 2 * m_odd k then if r % 2 = 0 then 2 * k + 1 else 0
    else if r < 2 * m_odd k + 2 * m_even k then
      if (r - 2 * m_odd k) % 2 = 0 then 2 * k + 2 else 0
    else γ k
  let t : ℕ → ℝ := fun n ↦
    if n - start (blk n) = 2 * m_odd (blk n) + 2 * m_even (blk n) then 1 / 2 else 0
  let x : ℕ → H := Nat.rec x₀ fun n prev ↦ convexProjection (S (α n)) prev
  have hx_alt : ∀ (a₀ c₁ c₂ m : ℕ),
      (∀ j < m, α (a₀ + 2 * j) = c₁ ∧ α (a₀ + 2 * j + 1) = c₂) →
      x (a₀ + 2 * m) = (convexProjection (S c₂) ∘ convexProjection (S c₁))^[m] (x a₀) := by
    intro a₀ c₁ c₂ m hα
    induction m with
    | zero => simp
    | succ m ih =>
      have h2 := hα m (Nat.lt_succ_self m)
      rw [show a₀ + 2 * (m + 1) = (a₀ + 2 * m + 1) + 1 by omega]
      change convexProjection (S (α (a₀ + 2 * m + 1)))
        (convexProjection (S (α (a₀ + 2 * m))) (x (a₀ + 2 * m))) = _
      rw [h2.1, h2.2, ih fun j hj ↦ hα j (Nat.lt_succ_of_lt hj), Function.iterate_succ_apply']
      rfl
  have hodd_blk : ∀ k, x (start k) = z k → x (start k + 2 * m_odd k) = y_odd k := fun k hzk ↦ by
    rw [hy_odd k, ← hzk]
    exact hx_alt (start k) (2 * k + 1) 0 (m_odd k) fun j hj ↦ by
      have hb1 : blk (start k + 2 * j) = k := hblk_eq k (2 * j) (by dsimp only [L]; omega)
      have hb2 : blk (start k + 2 * j + 1) = k := by
        rw [Nat.add_assoc]; exact hblk_eq k (2 * j + 1) (by dsimp only [L]; omega)
      refine ⟨?_, ?_⟩
      · dsimp only [α]; rw [hb1, Nat.add_sub_cancel_left]
        simp only [show 2 * j < 2 * m_odd k by omega, show (2 * j) % 2 = 0 by omega, ↓reduceIte]
      · dsimp only [α]; rw [hb2, show start k + 2 * j + 1 - start k = 2 * j + 1 by omega]
        simp only [show 2 * j + 1 < 2 * m_odd k by omega,
          show (2 * j + 1) % 2 ≠ 0 by omega, ↓reduceIte]
  have heven_blk : ∀ k, x (start k + 2 * m_odd k) = y_odd k →
      x (start k + 2 * m_odd k + 2 * m_even k) = y_even k := fun k hok ↦ by
    rw [hy_even k, ← hok]
    exact hx_alt (start k + 2 * m_odd k) (2 * k + 2) 0 (m_even k) fun j hj ↦ by
      have hb1 : blk (start k + 2 * m_odd k + 2 * j) = k := by
        rw [Nat.add_assoc]; exact hblk_eq k (2 * m_odd k + 2 * j) (by dsimp only [L]; omega)
      have hb2 : blk (start k + 2 * m_odd k + 2 * j + 1) = k := by
        rw [show start k + 2 * m_odd k + 2 * j + 1 = start k + (2 * m_odd k + 2 * j + 1) by omega]
        exact hblk_eq k (2 * m_odd k + 2 * j + 1) (by dsimp only [L]; omega)
      refine ⟨?_, ?_⟩
      · dsimp only [α]
        rw [hb1, show start k + 2 * m_odd k + 2 * j - start k = 2 * m_odd k + 2 * j by omega]
        simp only [show ¬ (2 * m_odd k + 2 * j < 2 * m_odd k) by omega,
          show 2 * m_odd k + 2 * j < 2 * m_odd k + 2 * m_even k by omega,
          show (2 * m_odd k + 2 * j - 2 * m_odd k) % 2 = 0 by omega, ↓reduceIte]
      · dsimp only [α]
        rw [hb2, show start k + 2 * m_odd k + 2 * j + 1 - start k =
          2 * m_odd k + 2 * j + 1 by omega]
        simp only [show ¬ (2 * m_odd k + 2 * j + 1 < 2 * m_odd k) by omega,
          show 2 * m_odd k + 2 * j + 1 < 2 * m_odd k + 2 * m_even k by omega,
          show (2 * m_odd k + 2 * j + 1 - 2 * m_odd k) % 2 ≠ 0 by omega, ↓reduceIte]
  have hx_ckpt : ∀ k, x (start k) = z k ∧ x (start k + 2 * m_odd k) = y_odd k ∧
      x (start k + 2 * m_odd k + 2 * m_even k) = y_even k := by
    intro k
    induction k with
    | zero =>
      have h0 : x (start 0) = z 0 := by simp [start, x, hz0]
      exact ⟨h0, hodd_blk 0 h0, heven_blk 0 (hodd_blk 0 h0)⟩
    | succ k ih =>
      have hzk1 : x (start (k + 1)) = z (k + 1) := by
        rw [show start (k + 1) = (start k + 2 * m_odd k + 2 * m_even k) + 1 by
          rw [hstart_succ]; dsimp only [L]; omega, hz_succ k]
        change convexProjection (S (α (start k + 2 * m_odd k + 2 * m_even k)))
          (x (start k + 2 * m_odd k + 2 * m_even k)) = convexProjection (S (γ k)) (y_even k)
        have hb : blk (start k + 2 * m_odd k + 2 * m_even k) = k := by
          rw [Nat.add_assoc]
          exact hblk_eq k (2 * m_odd k + 2 * m_even k) (by dsimp only [L]; omega)
        have hα_last : α (start k + 2 * m_odd k + 2 * m_even k) = γ k := by
          dsimp only [α]
          rw [hb, show start k + 2 * m_odd k + 2 * m_even k - start k =
            2 * m_odd k + 2 * m_even k by omega]
          simp only [show ¬ (2 * m_odd k + 2 * m_even k < 2 * m_odd k) by omega,
            show ¬ (2 * m_odd k + 2 * m_even k < 2 * m_odd k + 2 * m_even k) by omega, ↓reduceIte]
        rw [hα_last, ih.2.2]
      exact ⟨hzk1, hodd_blk (k + 1) hzk1, heven_blk (k + 1) (hodd_blk (k + 1) hzk1)⟩
  refine ⟨t, x, α, fun n ↦ by dsimp only [t]; split_ifs <;> constructor <;> norm_num,
    fun n ↦ by dsimp only [t]; split_ifs <;> norm_num, ?_, ?_, ?_, ?_⟩
  · rw [isRemoteProjectionSeq_iff]; refine ⟨rfl, fun n ↦ ⟨rfl, ?_⟩⟩
    dsimp only [t]; split_ifs with heq
    · set k := blk n with hk_def
      have hge : start k ≤ n := hk_def ▸ hblk_ge n
      have hn_eq : n = start k + 2 * m_odd k + 2 * m_even k := by omega
      have hα_eq : α n = γ k := by
        dsimp only [α]; rw [← hk_def, heq]
        simp only [show ¬ (2 * m_odd k + 2 * m_even k < 2 * m_odd k) by omega,
          show ¬ (2 * m_odd k + 2 * m_even k <
            2 * m_odd k + 2 * m_even k) by omega, ↓reduceIte]
      have hx_eq : x n = y_even k := by rw [hn_eq]; exact (hx_ckpt k).2.2
      rw [hα_eq, hx_eq]; exact hγ_rem k
    · rw [zero_mul]; exact Metric.infDist_nonneg
  · intro N
    let n := start N + 2 * m_odd N + 2 * m_even N
    refine ⟨n, le_trans (hstart_mono.id_le N) (by omega), ?_⟩
    have hb : blk n = N := by
      dsimp only [n]; rw [Nat.add_assoc]
      exact hblk_eq N (2 * m_odd N + 2 * m_even N) (by dsimp only [L]; omega)
    have hsub : n - start N = 2 * m_odd N + 2 * m_even N := by dsimp only [n]; omega
    dsimp only [t]; simp only [hb, hsub, ↓reduceIte, le_rfl]
  · intro k; exact ⟨start k + 2 * m_odd k, le_trans (hstart_mono.id_le k) (by omega),
      (hx_ckpt k).2.1⟩
  · intro k; exact ⟨start k + 2 * m_odd k + 2 * m_even k,
      le_trans (hstart_mono.id_le k) (by omega), (hx_ckpt k).2.2⟩

/-- **Sharp Repaired Example 3 (`\label{weak_div}`, `main.tex:692-840`)**: In every
infinite-dimensional real Hilbert space `H`, there exist a countable family `C : ℕ → Set H` of
closed convex sets with nonempty intersection, weakness parameters `t : ℕ → [0, 1]`, a starting
point `x₀ : H`, and a remote projection sequence `(x, α)` such that:
1. `∀ N, ∃ n ≥ N, 1 / 2 ≤ t n` (hence `1 / 2 ≤ Filter.limsup t atTop`, `0 < Filter.limsup t atTop`,
   and `¬ Summable (fun n ↦ t n ^ 2)`), and
2. `x` does not converge weakly (`¬ ∃ w : H, TendstoWeakly x w`). -/
theorem example_weak_div_repaired (hinf : ¬ FiniteDimensional ℝ H) :
    ∃ (C : ℕ → Set H) (t : ℕ → ℝ) (x₀ : H) (x : ℕ → H) (α : ℕ → ℕ),
      (∀ n, IsClosed (C n) ∧ Convex ℝ (C n)) ∧
      (⋂ n, C n).Nonempty ∧
      (∀ n, t n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n, t n < 1) ∧
      IsRemoteProjectionSeq C t x₀ x α ∧
      (∀ N : ℕ, ∃ n ≥ N, (1 / 2 : ℝ) ≤ t n) ∧
      (1 / 2 : ℝ) ≤ Filter.limsup t atTop ∧
      0 < Filter.limsup t atTop ∧
      ¬ Summable (fun n ↦ t n ^ 2) ∧
      ¬ ∃ w : H, TendstoWeakly x w := by
  obtain ⟨seq, hseq_norm, hseq_orth⟩ := exists_orthonormal_nat_of_not_finiteDimensional hinf
  let u : H := seq 0
  let v : H := seq 1
  let e : ℕ → H := fun k ↦ seq (k + 2)
  have hu_norm : ‖u‖ = 1 := hseq_norm 0
  have hv_norm : ‖v‖ = 1 := hseq_norm 1
  have he_norm : ∀ k, ‖e k‖ = 1 := fun k ↦ hseq_norm (k + 2)
  have huv : ⟪u, v⟫_ℝ = 0 := hseq_orth 0 1 (by omega)
  have heu : ∀ k, ⟪e k, u⟫_ℝ = 0 := fun k ↦ hseq_orth (k + 2) 0 (by omega)
  have hue : ∀ k, ⟪u, e k⟫_ℝ = 0 := fun k ↦ hseq_orth 0 (k + 2) (by omega)
  have hev : ∀ k, ⟪e k, v⟫_ℝ = 0 := fun k ↦ hseq_orth (k + 2) 1 (by omega)
  have hee : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℝ = 0 := fun i j hij ↦ hseq_orth (i + 2) (j + 2) (by omega)
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
  let ε : ℕ → ℝ := fun n ↦ (1 / 400 : ℝ) * (1 / 4 : ℝ) ^ n
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hsqrt_ε : ∀ n, Real.sqrt (ε n) = (1 / 20 : ℝ) * (1 / 2 : ℝ) ^ n := fun n ↦ by
    dsimp only [ε]
    rw [show (1 / 400 : ℝ) * (1 / 4 : ℝ) ^ n = ((1 / 20 : ℝ) * (1 / 2 : ℝ) ^ n) ^ 2 by
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
  have hε_le_sqrt : ∀ n, ε n ≤ Real.sqrt (ε n) := fun n ↦ by
    rw [hsqrt_ε n]; dsimp only [ε]
    have hpow : (1 / 4 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) n]
  have hε_anti : Antitone ε := antitone_nat_of_succ_le fun n ↦ by
    dsimp only [ε]; rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) n]
  have hli_orth : ∀ {a b : H}, ‖a‖ = 1 → ‖b‖ = 1 → ⟪a, b⟫_ℝ = 0 →
      LinearIndependent ℝ ![a, b] := by
    intro a b ha hb hab
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hsum : g 0 • a + g 1 • b = 0 := by simpa [Fin.sum_univ_two] using hg
    have ha2 : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
    have hb2 : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
    have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm, hab]
    have h0 : g 0 = 0 := by
      have := congrArg (fun z ↦ ⟪z, a⟫_ℝ) hsum
      simp only [inner_add_left, inner_smul_left, inner_zero_left, conj_trivial, ha2, hba,
        mul_one, mul_zero, add_zero] at this; exact this
    have h1 : g 1 = 0 := by
      have := congrArg (fun z ↦ ⟪z, b⟫_ℝ) hsum
      simp only [inner_add_left, inner_smul_left, inner_zero_left, conj_trivial, hb2, hab,
        mul_one, mul_zero, zero_add] at this; exact this
    fin_cases i <;> assumption
  let oddSpec := fun k ↦ lemmaA_rotation_cone (a := e k) (b := u) (c := v)
    (by rw [he_norm k, hu_norm]) (by rw [he_norm k]; norm_num)
    (hli_orth (he_norm k) hu_norm (heu k)) hv_ne (hev k) huv (hε_pos (2 * k))
  let evenSpec := fun k ↦ lemmaA_rotation_cone (a := u) (b := e (k + 1)) (c := v)
    (by rw [hu_norm, he_norm (k + 1)]) (by rw [hu_norm]; norm_num)
    (hli_orth hu_norm (he_norm (k + 1)) (hue (k + 1))) hv_ne huv (hev (k + 1))
    (hε_pos (2 * k + 1))
  let K_odd : ℕ → Set H := fun k ↦ (oddSpec k).choose
  let m_odd : ℕ → ℕ := fun k ↦ (oddSpec k).choose_spec.choose
  have hK_odd := fun k ↦ (oddSpec k).choose_spec.choose_spec
  let K_even : ℕ → Set H := fun k ↦ (evenSpec k).choose
  let m_even : ℕ → ℕ := fun k ↦ (evenSpec k).choose_spec.choose
  have hK_even := fun k ↦ (evenSpec k).choose_spec.choose_spec
  let M_odd : ℕ → Submodule ℝ H := fun k ↦ Submodule.span ℝ ({e k, u, v} : Set H)
  let M_even : ℕ → Submodule ℝ H := fun k ↦ Submodule.span ℝ ({u, e (k + 1), v} : Set H)
  have hM_odd_proj : ∀ k, (M_odd k).HasOrthogonalProjection := fun k ↦ by
    have : FiniteDimensional ℝ (M_odd k) := FiniteDimensional.span_of_finite ℝ (by simp)
    exact Submodule.hasOrthogonalProjection_iff_isClosed.mpr
      (Submodule.isClosed_of_finiteDimensional _)
  have hM_even_proj : ∀ k, (M_even k).HasOrthogonalProjection := fun k ↦ by
    have : FiniteDimensional ℝ (M_even k) := FiniteDimensional.span_of_finite ℝ (by simp)
    exact Submodule.hasOrthogonalProjection_iff_isClosed.mpr
      (Submodule.isClosed_of_finiteDimensional _)
  let D : Set H := (((ℝ ∙ v)ᗮ : Submodule ℝ H) : Set H)
  have hDcl : IsClosed D := Submodule.isClosed_orthogonal _
  have hDconv : Convex ℝ D := Submodule.convex _
  have hD0 : (0 : H) ∈ D := Submodule.zero_mem _
  let S : ℕ → Set H := fun n ↦
    match n with
    | 0 => D
    | n' + 1 =>
      if n' % 2 = 0 then
        have := hM_odd_proj (n' / 2)
        {z : H | (M_odd (n' / 2)).starProjection z ∈ K_odd (n' / 2)}
      else
        have := hM_even_proj (n' / 2)
        {z : H | (M_even (n' / 2)).starProjection z ∈ K_even (n' / 2)}
  have hS_odd : ∀ k, S (2 * k + 1) =
      (have := hM_odd_proj k; {z : H | (M_odd k).starProjection z ∈ K_odd k}) := fun k ↦ by
    dsimp only [S]
    simp only [show (2 * k) % 2 = 0 by omega, ↓reduceIte, show (2 * k) / 2 = k by omega]
  have hS_even : ∀ k, S (2 * k + 2) =
      (have := hM_even_proj k; {z : H | (M_even k).starProjection z ∈ K_even k}) := fun k ↦ by
    dsimp only [S]
    simp only [show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte, show (2 * k + 1) / 2 = k by omega]
  have hS_cl_conv_0 : ∀ n, IsClosed (S n) ∧ Convex ℝ (S n) ∧ (0 : H) ∈ S n := by
    intro n; rcases n with _ | n'
    · exact ⟨hDcl, hDconv, hD0⟩
    · rcases Nat.even_or_odd n' with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [show n' + 1 = 2 * k + 1 by omega, hS_odd k]; have := hM_odd_proj k
        have hcyl := convexProjection_cylinder (M := M_odd k)
          ⟨0, (hK_odd k).2.2.2.1⟩ (hK_odd k).2.1 (hK_odd k).2.2.1 (hK_odd k).2.2.2.2.2.1
        exact ⟨hcyl.1, hcyl.2.1, by
          change (M_odd k).starProjection 0 ∈ K_odd k; rw [map_zero]; exact (hK_odd k).2.2.2.1⟩
      · rw [show n' + 1 = 2 * k + 2 by omega, hS_even k]; have := hM_even_proj k
        have hcyl := convexProjection_cylinder (M := M_even k)
          ⟨0, (hK_even k).2.2.2.1⟩ (hK_even k).2.1 (hK_even k).2.2.1 (hK_even k).2.2.2.2.2.1
        exact ⟨hcyl.1, hcyl.2.1, by
          change (M_even k).starProjection 0 ∈ K_even k; rw [map_zero]; exact (hK_even k).2.2.2.1⟩
  have htrick_odd : ∀ k,
      ‖(convexProjection (S 0) ∘ convexProjection (S (2 * k + 1)))^[m_odd k] (e k) - u‖ <
        ε (2 * k) := fun k ↦ by
    rw [hS_odd k]; have := hM_odd_proj k
    rw [iterate_altProj_cylinder_eq (he_norm k) hu_norm hv_norm (heu k) (hev k) huv
      ⟨0, (hK_odd k).2.2.2.1⟩ (hK_odd k).2.1 (hK_odd k).2.2.1 (hK_odd k).2.2.2.2.2.1 (m_odd k)]
    exact (hK_odd k).2.2.2.2.2.2
  have htrick_even : ∀ k,
      ‖(convexProjection (S 0) ∘ convexProjection (S (2 * k + 2)))^[m_even k] u - e (k + 1)‖ <
        ε (2 * k + 1) := fun k ↦ by
    rw [hS_even k]; have := hM_even_proj k
    rw [iterate_altProj_cylinder_eq hu_norm (he_norm (k + 1)) hv_norm
      (hue (k + 1)) huv (hev (k + 1))
      ⟨0, (hK_even k).2.2.2.1⟩ (hK_even k).2.1 (hK_even k).2.2.1 (hK_even k).2.2.2.2.2.1
      (m_even k)]
    exact (hK_even k).2.2.2.2.2.2
  have hkissing : ∀ k n,
      ‖e (k + 1) - convexProjection (S n) (e (k + 1))‖ ≤ 3 * Real.sqrt (ε (2 * k + 1)) := by
    intro k n
    rw [← infDist_eq_norm_sub_convexProjection ⟨0, (hS_cl_conv_0 n).2.2⟩
      (hS_cl_conv_0 n).1 (hS_cl_conv_0 n).2.1]
    rcases n with _ | n'
    · rw [Metric.infDist_zero_of_mem
        (by rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right,
          real_inner_comm]; exact hev (k + 1))]
      positivity
    · rcases Nat.even_or_odd n' with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [show n' + 1 = 2 * j + 1 by omega, hS_odd j]; have := hM_odd_proj j
        rw [(convexProjection_cylinder (M := M_odd j) ⟨0, (hK_odd j).2.2.2.1⟩ (hK_odd j).2.1
          (hK_odd j).2.2.1 (hK_odd j).2.2.2.2.2.1).2.2.2.2 (e (k + 1))]
        by_cases hjk : j = k + 1
        · subst hjk
          rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (by simp))]
          have hda := lemmaA_dist_a_le (by rw [he_norm (k + 1), hu_norm])
            (hK_odd (k + 1)).2.1 (hK_odd (k + 1)).2.2.1 (hK_odd (k + 1)).2.2.2.1
            (hK_odd (k + 1)).2.2.2.2.1 (hK_odd (k + 1)).1 (hε_pos (2 * (k + 1)))
            (hK_odd (k + 1)).2.2.2.2.2.2
          rw [he_norm (k + 1), mul_one] at hda
          have hε_le : ε (2 * (k + 1)) ≤ ε (2 * k + 1) := hε_anti (by omega)
          have hsq9 : Real.sqrt 9 = 3 := by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          have hcalc : Real.sqrt (2 * ε (2 * (k + 1))) ≤ 3 * Real.sqrt (ε (2 * k + 1)) := calc
            Real.sqrt (2 * ε (2 * (k + 1))) ≤ Real.sqrt (9 * ε (2 * k + 1)) :=
              Real.sqrt_le_sqrt (by linarith [hε_pos (2 * (k + 1))])
            _ = 3 * Real.sqrt (ε (2 * k + 1)) := by rw [Real.sqrt_mul (by norm_num), hsq9]
          exact hda.trans hcalc
        · rw [starProjection_span3_eq_zero_of_orth (hee j (k + 1) hjk) (hue (k + 1))
            (by rw [real_inner_comm]; exact hev (k + 1)),
            Metric.infDist_zero_of_mem (hK_odd j).2.2.2.1]; positivity
      · rw [show n' + 1 = 2 * j + 2 by omega, hS_even j]; have := hM_even_proj j
        rw [(convexProjection_cylinder (M := M_even j) ⟨0, (hK_even j).2.2.2.1⟩ (hK_even j).2.1
          (hK_even j).2.2.1 (hK_even j).2.2.2.2.2.1).2.2.2.2 (e (k + 1))]
        by_cases hjk : j = k
        · subst j
          rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (by simp))]
          have hdb := lemmaA_dist_b_le (by rw [hu_norm, he_norm (k + 1)])
            (hK_even k).2.1 (hK_even k).2.2.1 (hK_even k).2.2.2.1
            (hK_even k).1 (hε_pos (2 * k + 1)) (hK_even k).2.2.2.2.2.2
          rw [hu_norm, mul_one] at hdb
          have hsq4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          have hsq2 : Real.sqrt (2 * ε (2 * k + 1)) ≤ 2 * Real.sqrt (ε (2 * k + 1)) := calc
            Real.sqrt (2 * ε (2 * k + 1)) ≤ Real.sqrt (4 * ε (2 * k + 1)) :=
              Real.sqrt_le_sqrt (by linarith [hε_pos (2 * k + 1)])
            _ = 2 * Real.sqrt (ε (2 * k + 1)) := by rw [Real.sqrt_mul (by norm_num), hsq4]
          linarith [hε_le_sqrt (2 * k + 1)]
        · rw [starProjection_span3_eq_zero_of_orth (hue (k + 1)) (hee (j + 1) (k + 1) (by omega))
            (by rw [real_inner_comm]; exact hev (k + 1)),
            Metric.infDist_zero_of_mem (hK_even j).2.2.2.1]; positivity
  -- Assemble rounds via `block_schedule_of_rounds`
  have hex_half : ∀ y : H, ∃ γ : ℕ,
      (1 / 2 : ℝ) * (⨆ n : ℕ, Metric.infDist y (S n)) ≤ Metric.infDist y (S γ) := fun y ↦ by
    set s := ⨆ n : ℕ, Metric.infDist y (S n)
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ Metric.infDist y (S n)) :=
      bddAbove_range_infDist_of_mem_iInter (a := 0)
        (Set.mem_iInter.mpr fun n ↦ (hS_cl_conv_0 n).2.2) y
    have hs_nn : 0 ≤ s := Metric.infDist_nonneg.trans (le_ciSup hbdd 0)
    by_cases hs0 : s = 0
    · exact ⟨0, by rw [hs0, mul_zero]; exact Metric.infDist_nonneg⟩
    · obtain ⟨γ, hγ⟩ := exists_lt_of_lt_ciSup
        (show (1 / 2 : ℝ) * s < s by linarith [lt_of_le_of_ne hs_nn (Ne.symm hs0)])
      exact ⟨γ, hγ.le⟩
  let pickIdx : H → ℕ := fun y ↦ (hex_half y).choose
  let z : ℕ → H := Nat.rec (e 0) fun k zk ↦
    let y1 := (convexProjection (S 0) ∘ convexProjection (S (2 * k + 1)))^[m_odd k] zk
    let y2 := (convexProjection (S 0) ∘ convexProjection (S (2 * k + 2)))^[m_even k] y1
    convexProjection (S (pickIdx y2)) y2
  let y_odd : ℕ → H := fun k ↦
    (convexProjection (S 0) ∘ convexProjection (S (2 * k + 1)))^[m_odd k] (z k)
  let y_even : ℕ → H := fun k ↦
    (convexProjection (S 0) ∘ convexProjection (S (2 * k + 2)))^[m_even k] (y_odd k)
  let γ : ℕ → ℕ := fun k ↦ pickIdx (y_even k)
  obtain ⟨t, x, α, ht_Icc, ht_lt, hrem, hfreq_half, hckpt_odd, hckpt_even⟩ :=
    block_schedule_of_rounds S m_odd m_even (e 0) z y_odd y_even γ rfl
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun k ↦ (hex_half (y_even k)).choose_spec)
  have hlimsup_ge : (1 / 2 : ℝ) ≤ Filter.limsup t atTop :=
    le_limsup_of_frequently_le (Filter.frequently_atTop.mpr hfreq_half)
      ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ (ht_Icc n).2)⟩
  have hnot_summable : ¬ Summable (fun n ↦ t n ^ 2) := fun hsum ↦ by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero) (1 / 4) (by norm_num)
    obtain ⟨n, hn, htn⟩ := hfreq_half N
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
    nlinarith
  -- Error bounds and failure of weak convergence
  let E : ℕ → ℝ := fun k ↦
    ∑ j ∈ Finset.range (2 * k), ε j + 3 * ∑ j ∈ Finset.range k, Real.sqrt (ε (2 * j + 1))
  have hE_bound : ∀ k, E k + ε (2 * k) + ε (2 * k + 1) < 2 / 5 := fun k ↦ by
    have hgeom : ∑ j ∈ Finset.range (2 * k + 2), Real.sqrt (ε j) < 1 / 10 := by
      rw [show ∑ j ∈ Finset.range (2 * k + 2), Real.sqrt (ε j) =
        (1 / 20 : ℝ) * ∑ j ∈ Finset.range (2 * k + 2), (1 / 2 : ℝ) ^ j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hsqrt_ε j,
        geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      rw [show ((1 / 2 : ℝ) ^ (2 * k + 2) - 1) / (1 / 2 - 1) =
        2 * (1 - (1 / 2 : ℝ) ^ (2 * k + 2)) by ring]
      linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * k + 2) by positivity]
    have hsum1 : ∑ j ∈ Finset.range (2 * k + 2), ε j ≤
        ∑ j ∈ Finset.range (2 * k + 2), Real.sqrt (ε j) :=
      Finset.sum_le_sum fun j _ ↦ hε_le_sqrt j
    have hsum1_split : ∑ j ∈ Finset.range (2 * k + 2), ε j =
        ∑ j ∈ Finset.range (2 * k), ε j + ε (2 * k) + ε (2 * k + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsum2 : ∑ j ∈ Finset.range k, Real.sqrt (ε (2 * j + 1)) ≤
        ∑ j ∈ Finset.range (2 * k + 2), Real.sqrt (ε j) := by
      rw [show ∑ j ∈ Finset.range k, Real.sqrt (ε (2 * j + 1)) =
        ∑ i ∈ (Finset.range k).image (fun j ↦ 2 * j + 1), Real.sqrt (ε i) by
          rw [Finset.sum_image]; intro a _ b _ hab; dsimp only at hab; omega]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
        (fun _ _ _ ↦ Real.sqrt_nonneg _)
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    dsimp only [E]; linarith
  have herr_step : ∀ k, ‖z k - e k‖ ≤ E k →
      ‖y_odd k - u‖ ≤ E k + ε (2 * k) ∧
      ‖y_even k - e (k + 1)‖ ≤ E k + ε (2 * k) + ε (2 * k + 1) := fun k hzk ↦ by
    have hodd : ‖y_odd k - u‖ ≤ E k + ε (2 * k) := by
      have htri := norm_sub_le_norm_sub_add_norm_sub
        ((convexProjection (S 0) ∘ convexProjection (S (2 * k + 1)))^[m_odd k] (z k))
        ((convexProjection (S 0) ∘ convexProjection (S (2 * k + 1)))^[m_odd k] (e k)) u
      have hlip := iterate_altProj_norm_sub_le ⟨0, (hS_cl_conv_0 (2 * k + 1)).2.2⟩
        (hS_cl_conv_0 (2 * k + 1)).1 (hS_cl_conv_0 (2 * k + 1)).2.1
        ⟨0, hD0⟩ hDcl hDconv (m_odd k) (z k) (e k)
      linarith [htrick_odd k]
    have heven : ‖y_even k - e (k + 1)‖ ≤ E k + ε (2 * k) + ε (2 * k + 1) := by
      have htri := norm_sub_le_norm_sub_add_norm_sub
        ((convexProjection (S 0) ∘ convexProjection (S (2 * k + 2)))^[m_even k] (y_odd k))
        ((convexProjection (S 0) ∘ convexProjection (S (2 * k + 2)))^[m_even k] u) (e (k + 1))
      have hlip := iterate_altProj_norm_sub_le ⟨0, (hS_cl_conv_0 (2 * k + 2)).2.2⟩
        (hS_cl_conv_0 (2 * k + 2)).1 (hS_cl_conv_0 (2 * k + 2)).2.1
        ⟨0, hD0⟩ hDcl hDconv (m_even k) (y_odd k) u
      linarith [htrick_even k]
    exact ⟨hodd, heven⟩
  have herr_z : ∀ k, ‖z k - e k‖ ≤ E k := fun k ↦ by
    induction k with
    | zero => simp [z, E]
    | succ k ih =>
      have heven := (herr_step k ih).2
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (convexProjection (S (γ k)) (y_even k))
        (convexProjection (S (γ k)) (e (k + 1))) (e (k + 1))
      have hlip := convexProjection_norm_sub_le ⟨0, (hS_cl_conv_0 (γ k)).2.2⟩
        (hS_cl_conv_0 (γ k)).1 (hS_cl_conv_0 (γ k)).2.1 (y_even k) (e (k + 1))
      have hkiss := hkissing k (γ k); rw [norm_sub_rev] at hkiss
      have hE_succ : E (k + 1) =
          E k + ε (2 * k) + ε (2 * k + 1) + 3 * Real.sqrt (ε (2 * k + 1)) := by
        dsimp only [E]
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ]; ring
      change ‖convexProjection (S (γ k)) (y_even k) - e (k + 1)‖ ≤ E (k + 1); linarith
  have hnot_weak : ¬ ∃ w : H, TendstoWeakly x w := by
    rintro ⟨w, hw⟩
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendstoWeakly_iff_forall_inner.mp hw u))
      (1 / 10) (by norm_num)
    obtain ⟨n₁, hn₁, hx₁⟩ := hckpt_odd N
    obtain ⟨n₂, hn₂, hx₂⟩ := hckpt_even N
    have h1 : 3 / 5 < ⟪u, x n₁⟫_ℝ := by
      rw [hx₁]
      have hsplit : ⟪u, y_odd N⟫_ℝ = ⟪u, u⟫_ℝ + ⟪u, y_odd N - u⟫_ℝ := by
        rw [inner_sub_right]; ring
      have hu2 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
      have hcs : |⟪u, y_odd N - u⟫_ℝ| ≤ ‖y_odd N - u‖ := by
        have := abs_real_inner_le_norm u (y_odd N - u); rwa [hu_norm, one_mul] at this
      linarith [(herr_step N (herr_z N)).1, hE_bound N, hε_pos (2 * N + 1), (abs_le.mp hcs).1]
    have h2 : ⟪u, x n₂⟫_ℝ < 2 / 5 := by
      rw [hx₂]
      have hsplit : ⟪u, y_even N⟫_ℝ = ⟪u, e (N + 1)⟫_ℝ + ⟪u, y_even N - e (N + 1)⟫_ℝ := by
        rw [inner_sub_right]; ring
      have hcs : |⟪u, y_even N - e (N + 1)⟫_ℝ| ≤ ‖y_even N - e (N + 1)‖ := by
        have := abs_real_inner_le_norm u (y_even N - e (N + 1)); rwa [hu_norm, one_mul] at this
      rw [hsplit, hue (N + 1), zero_add]
      linarith [(herr_step N (herr_z N)).2, hE_bound N, (abs_le.mp hcs).2]
    have hd1 := hN n₁ hn₁; have hd2 := hN n₂ hn₂
    rw [Real.dist_eq] at hd1 hd2
    linarith [(abs_lt.mp hd1).2, (abs_lt.mp hd2).1]
  exact ⟨S, t, e 0, x, α, fun n ↦ ⟨(hS_cl_conv_0 n).1, (hS_cl_conv_0 n).2.1⟩,
    ⟨0, Set.mem_iInter.mpr fun n ↦ (hS_cl_conv_0 n).2.2⟩, ht_Icc, ht_lt, hrem, hfreq_half,
    hlimsup_ge, lt_of_lt_of_le (by norm_num) hlimsup_ge, hnot_summable, hnot_weak⟩

end RepairedExample3

end Papers.arxiv_2312_17574
end
end
