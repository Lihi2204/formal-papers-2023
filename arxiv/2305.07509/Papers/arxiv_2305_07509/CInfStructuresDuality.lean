module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. Pan-Collantes, C. Muriel, A. Ruiz, J.
   L. Romero, "$\mathcal{C}^{\infty}$-structures in the integration of involutive
   distributions", arXiv:2305.07509, https://arxiv.org/abs/2305.07509, DOI:
   https://doi.org/10.1088/1402-4896/ace403. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07509.CInfStructures

/-!
# Dually $\mathcal{Z}$-Related $\mathcal{C}^{\infty}$-Structures (Section 3.2)

This module proves Remark 3.2 of Pan-Collantes, Muriel, Ruiz, and Romero (`arXiv:2305.07509v1`):
given an involutive distribution $\mathcal{Z} = \mathcal{S}(\{Z_1,\ldots,Z_r\})$, a
$\mathcal{C}^\infty$-structure $\langle X_1,\ldots,X_m\rangle$ for $\mathcal{Z}$, and an
$(r+m)$-form $\Omega$ on a manifold of dimension $r + m$ with nowhere-vanishing frame determinant
$\Delta = \det_{\Omega}(Z, X)$, the normalized contracted 1-forms `normalizedOneForm Omega Z X hdet`
form a $\mathcal{C}^\infty$-structure of 1-forms that is dually $\mathcal{Z}$-related to `X`.

## Main declarations

- `Papers.arxiv_2305_07509.normalizedOneForm_areDuallyZRelated`: Remark 3.2 (dually
  $\mathcal{Z}$-related $\mathcal{C}^\infty$-structure of normalized 1-forms).

## Source correspondence

- `01_estilo_Arxiv_original.tex` (`arXiv:2305.07509v1`), Section 3.2, Remark 3.2, Eqs. (16)–(19):
  `normalizedOneForm_areDuallyZRelated`.

## Formalization Notes

None in this section.
-/

public section

open Bundle Filter Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2305_07509

section Section3_2_Duality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem oneForm_apply_sub_duality {alpha : SmoothForm I M ℝ 1} {x : M}
    (v w : TangentSpace I x) :
    alpha.1 x ![v - w] = alpha.1 x ![v] - alpha.1 x ![w] := by
  have hupd : (![v - w] : Fin 1 → TangentSpace I x) = Function.update ![v] 0 (v - w) := by
    ext j; fin_cases j; rfl
  have h0 : Function.update (![v] : Fin 1 → TangentSpace I x) 0 v = ![v] := by
    ext j; fin_cases j; rfl
  have h1 : Function.update (![v] : Fin 1 → TangentSpace I x) 0 w = ![w] := by
    ext j; fin_cases j; rfl
  have h := (alpha.1 x).map_update_sub ![v] 0 v w
  rw [← hupd, h0, h1] at h
  exact h

private theorem oneForm_apply_sum {ι : Type*} (s : Finset ι) (alpha : SmoothForm I M ℝ 1)
    (x : M) (v : ι → TangentSpace I x) :
    alpha.1 x ![∑ b ∈ s, v b] = ∑ b ∈ s, alpha.1 x ![v b] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hz : (![(0 : TangentSpace I x)] : Fin 1 → TangentSpace I x) = 0 := by
        ext j; fin_cases j; rfl
      rw [Finset.sum_empty, Finset.sum_empty, hz, (alpha.1 x).map_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hupd : (![v a + ∑ b ∈ s, v b] : Fin 1 → TangentSpace I x) =
          Function.update ![v a] 0 (v a + ∑ b ∈ s, v b) := by
        ext j; fin_cases j; rfl
      have h0 : Function.update (![v a] : Fin 1 → TangentSpace I x) 0 (v a) = ![v a] := by
        ext j; fin_cases j; rfl
      have h1 : Function.update (![v a] : Fin 1 → TangentSpace I x) 0 (∑ b ∈ s, v b) =
          ![∑ b ∈ s, v b] := by
        ext j; fin_cases j; rfl
      have h := (alpha.1 x).map_update_add ![v a] 0 (v a) (∑ b ∈ s, v b)
      rw [← hupd, h0, h1] at h
      rw [h, ih]

private theorem oneForm_apply_smul_vec {alpha : SmoothForm I M ℝ 1} {x : M}
    (c : ℝ) (v : TangentSpace I x) :
    alpha.1 x ![c • v] = c * alpha.1 x ![v] := by
  have hupd : (![c • v] : Fin 1 → TangentSpace I x) = Function.update ![v] 0 (c • v) := by
    ext j; fin_cases j; rfl
  have h0 : Function.update (![v] : Fin 1 → TangentSpace I x) 0 v = ![v] := by
    ext j; fin_cases j; rfl
  have h := (alpha.1 x).map_update_smul ![v] 0 c v
  rw [← hupd, h0] at h
  exact h

private theorem cam_map_update_sum {ι α : Type*} {n : ℕ}
    [AddCommGroup α] [Module ℝ α] [TopologicalSpace α]
    (f : ContinuousAlternatingMap ℝ α ℝ (Fin n)) (m : Fin n → α) (i : Fin n)
    (s : Finset ι) (g : ι → α) :
    f (Function.update m i (∑ j ∈ s, g j)) = ∑ j ∈ s, f (Function.update m i (g j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      have h0 := f.map_update_smul m i (0 : ℝ) 0
      simp only [zero_smul] at h0
      exact h0
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, f.map_update_add, ih]

private theorem linearIndependent_of_frameDet_ne_zero {r m : ℕ}
    (Omega : SmoothForm I M ℝ (r + m)) (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M)
    {x : M} (hdet : frameDet Omega Z X x ≠ 0) :
    LinearIndependent ℝ (fun j : Fin (r + m) ↦ Fin.append Z X j x) := by
  let v : Fin (r + m) → TangentSpace I x := fun j ↦ Fin.append Z X j x
  rw [Fintype.linearIndependent_iff]
  intro c hc u
  by_contra hcu
  have hv_u : v u = ∑ j ∈ Finset.univ.erase u, (-(c j / c u)) • v j := by
    have hsum_split := Finset.add_sum_erase Finset.univ (fun j ↦ c j • v j) (Finset.mem_univ u)
    have h1 : c u • v u = -(∑ j ∈ Finset.univ.erase u, c j • v j) :=
      eq_neg_of_add_eq_zero_left (hsum_split.trans hc)
    have h2 := congrArg ((c u)⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hcu, one_smul, smul_neg, Finset.smul_sum,
      ← Finset.sum_neg_distrib] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, ← neg_smul]
    congr 1
    ring
  have hdet0 : frameDet Omega Z X x = 0 := by
    rw [frameDet_apply]
    have hv_eq : Fin.append (fun i ↦ Z i x) (fun k ↦ X k x) = v := by
      ext j
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
      · simp [v]
      · simp [v]
    rw [hv_eq]
    have hv_upd : v =
        Function.update v u (∑ j ∈ Finset.univ.erase u, (-(c j / c u)) • v j) := by
      ext j
      by_cases hju : j = u
      · subst hju; rw [Function.update_self, hv_u]
      · rw [Function.update_of_ne hju]
    rw [hv_upd, cam_map_update_sum (Omega.1 x)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [(Omega.1 x).map_update_smul]
    have hne : j ≠ u := (Finset.mem_erase.mp hj).1
    have heq : Function.update v u (v j) j = Function.update v u (v j) u := by
      rw [Function.update_of_ne hne, Function.update_self]
    rw [(Omega.1 x).map_eq_zero_of_eq _ heq hne, smul_zero]
  exact hdet hdet0

private theorem mextDeriv_oneForm_apply_pair_local (eta : SmoothForm I M ℝ 1)
    (V W : SmoothVF I M) (x : M) :
    mextDeriv eta.1 x ![V x, W x] =
      mvfderiv I (fun y ↦ eta.1 y ![W y]) x (V x) -
        mvfderiv I (fun y ↦ eta.1 y ![V y]) x (W x) -
        eta.1 x ![mlieBracket I V W x] := by
  have hcartan := SmoothForm.lieDeriv_eq_interior_mextDeriv_add V eta
  have hpt : (SmoothForm.lieDeriv V eta).1 x ![W x] =
      (((mextDerivₗ I 1 eta).interior V).1 x ![W x]) +
        ((mextDerivₗ I 0 (eta.interior V)).1 x ![W x]) := by
    rw [hcartan, SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply]
  rw [SmoothForm.lieDeriv_apply_one V W eta x] at hpt
  have h1 : ((mextDerivₗ I 1 eta).interior V).1 x ![W x] = mextDeriv eta.1 x ![V x, W x] := by
    rw [SmoothForm.interior_apply, mextDerivₗ_apply]
  have h0_eq : eta.interior V = SmoothForm.ofFunction (contractOneForm V eta) := by
    ext y a
    have ha : a = 0 := Subsingleton.elim a 0
    rw [ha, SmoothForm.interior_apply, SmoothForm.coe_ofFunction,
      RoughForm.ofFunction_apply, contractOneForm_apply]
    have hcons : (Matrix.vecCons (V y) (0 : Fin 0 → TangentSpace I y)) = ![V y] := by
      ext j; fin_cases j; rfl
    rw [hcons]
  have h2 : (mextDerivₗ I 0 (eta.interior V)).1 x ![W x] =
      mvfderiv I (fun y ↦ eta.1 y ![V y]) x (W x) := by
    have hcf : (⇑(contractOneForm V eta) : M → ℝ) = fun y ↦ eta.1 y ![V y] :=
      funext fun y ↦ contractOneForm_apply V eta y
    rw [h0_eq, mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction_apply]
    change mvfderiv I (⇑(contractOneForm V eta)) x (W x) = _
    rw [hcf]
  rw [h1, h2] at hpt
  linarith

private theorem spanDistribution_le_of_forall_mem {r s : ℕ}
    {A : Fin r → SmoothVF I M} {B : Fin s → SmoothVF I M} {x : M}
    (h : ∀ i : Fin r, A i x ∈ spanDistribution B x) :
    spanDistribution A x ≤ spanDistribution B x := by
  intro v hv
  obtain ⟨c, rfl⟩ := (mem_spanDistribution_iff A x v).mp hv
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (h i)

private theorem spanDistribution_partialFrame_mono {r m : ℕ}
    (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M)
    {k₁ k₂ : Fin (m + 1)} (hk : k₁.1 ≤ k₂.1) (x : M) :
    spanDistribution (partialFrame Z X k₁) x ≤ spanDistribution (partialFrame Z X k₂) x := by
  refine spanDistribution_le_of_forall_mem fun a ↦ ?_
  refine Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) a
  · rw [partialFrame_castAdd]
    rw [← partialFrame_castAdd Z X k₂ b]
    exact generator_mem_spanDistribution (partialFrame Z X k₂) (Fin.castAdd k₂.1 b) x
  · have hb : b.1 < k₂.1 := lt_of_lt_of_le b.2 hk
    rw [partialFrame_natAdd]
    rw [← partialFrame_natAdd Z X k₂ ⟨b.1, hb⟩]
    exact generator_mem_spanDistribution (partialFrame Z X k₂) (Fin.natAdd r ⟨b.1, hb⟩) x

private theorem partialFrame_castSucc_castAdd {r m : ℕ}
    (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M) (k : Fin m) (a : Fin r) :
    partialFrame Z X k.castSucc (Fin.castAdd k.1 a) = Z a :=
  partialFrame_castAdd Z X k.castSucc a

private theorem partialFrame_castSucc_natAdd {r m : ℕ}
    (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M) (k : Fin m) (b : Fin k.1) :
    partialFrame Z X k.castSucc (Fin.natAdd r b) =
      X ⟨b.1, lt_of_lt_of_le b.2 (Nat.le_of_lt_succ k.castSucc.2)⟩ :=
  partialFrame_natAdd Z X k.castSucc b

private theorem mlieBracket_partialFrame_mem {r m : ℕ}
    {Z : Fin r → SmoothVF I M} {X : Fin m → SmoothVF I M}
    (hinv : IsInvolutiveDistribution I (spanDistribution Z))
    (hX : IsCInfStructure Z X) (k : Fin m) (a b : Fin (r + k.1)) (x : M) :
    mlieBracket I (partialFrame Z X k.castSucc a) (partialFrame Z X k.castSucc b) x ∈
      spanDistribution (partialFrame Z X k.castSucc) x := by
  have hZ_le : spanDistribution Z x ≤ spanDistribution (partialFrame Z X k.castSucc) x := by
    rw [← spanDistribution_partialFrame_zero Z X x]
    exact spanDistribution_partialFrame_mono Z X (Nat.zero_le k.1) x
  have hX_mem : ∀ j : Fin m, j.1 < k.1 →
      X j x ∈ spanDistribution (partialFrame Z X k.castSucc) x := by
    intro j hj
    have hgen : partialFrame Z X k.castSucc (Fin.natAdd r ⟨j.1, hj⟩) x = X j x := by
      rw [partialFrame_natAdd]
    rw [← hgen]
    exact generator_mem_spanDistribution (partialFrame Z X k.castSucc) (Fin.natAdd r ⟨j.1, hj⟩) x
  have hbr_sym : ∀ (idx : Fin m) (hidx : idx.1 < k.1) (w : Fin (r + idx.1)),
      mlieBracket I (X idx) (partialFrame Z X idx.castSucc w) x ∈
        spanDistribution (partialFrame Z X k.castSucc) x := by
    intro idx hidx w
    obtain ⟨lam, c, hbr⟩ := (hX idx).2 w
    rw [hbr x]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (hX_mem idx hidx))
      (Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ ?_)
    exact spanDistribution_partialFrame_mono Z X (Nat.le_of_lt hidx) x
      (generator_mem_spanDistribution (partialFrame Z X idx.castSucc) l x)
  refine Fin.addCases (fun a₁ ↦ Fin.addCases (fun b₁ ↦ ?_) (fun b₂ ↦ ?_) b)
    (fun a₂ ↦ Fin.addCases (fun b₁ ↦ ?_) (fun b₂ ↦ ?_) b) a
  · rw [partialFrame_castSucc_castAdd, partialFrame_castSucc_castAdd]
    exact hZ_le (hinv.mlieBracket_mem isOpen_univ
      ((Z a₁).contMDiff.contMDiffOn.mdifferentiableOn (by simp))
      ((Z b₁).contMDiff.contMDiffOn.mdifferentiableOn (by simp))
      (fun y _ ↦ generator_mem_spanDistribution Z a₁ y)
      (fun y _ ↦ generator_mem_spanDistribution Z b₁ y) (Set.mem_univ x))
  · let idx : Fin m := ⟨b₂.1, lt_of_lt_of_le b₂.2 (Nat.le_of_lt_succ k.castSucc.2)⟩
    have ha : partialFrame Z X k.castSucc (Fin.castAdd k.1 a₁) =
        partialFrame Z X idx.castSucc (Fin.castAdd idx.1 a₁) := by
      rw [partialFrame_castSucc_castAdd, partialFrame_castSucc_castAdd]
    have hb : partialFrame Z X k.castSucc (Fin.natAdd r b₂) = X idx :=
      partialFrame_castSucc_natAdd Z X k b₂
    rw [ha, hb, mlieBracket_swap, Pi.neg_apply]
    exact Submodule.neg_mem _ (hbr_sym idx b₂.2 (Fin.castAdd idx.1 a₁))
  · let idx : Fin m := ⟨a₂.1, lt_of_lt_of_le a₂.2 (Nat.le_of_lt_succ k.castSucc.2)⟩
    have ha : partialFrame Z X k.castSucc (Fin.natAdd r a₂) = X idx :=
      partialFrame_castSucc_natAdd Z X k a₂
    have hb : partialFrame Z X k.castSucc (Fin.castAdd k.1 b₁) =
        partialFrame Z X idx.castSucc (Fin.castAdd idx.1 b₁) := by
      rw [partialFrame_castSucc_castAdd, partialFrame_castSucc_castAdd]
    rw [ha, hb]
    exact hbr_sym idx a₂.2 (Fin.castAdd idx.1 b₁)
  · rcases lt_trichotomy a₂.1 b₂.1 with hlt | heq | hgt
    · let idx : Fin m := ⟨b₂.1, lt_of_lt_of_le b₂.2 (Nat.le_of_lt_succ k.castSucc.2)⟩
      have ha : partialFrame Z X k.castSucc (Fin.natAdd r a₂) =
          partialFrame Z X idx.castSucc (Fin.natAdd r ⟨a₂.1, hlt⟩) := by
        rw [partialFrame_castSucc_natAdd, partialFrame_castSucc_natAdd]
      have hb : partialFrame Z X k.castSucc (Fin.natAdd r b₂) = X idx :=
        partialFrame_castSucc_natAdd Z X k b₂
      rw [ha, hb, mlieBracket_swap, Pi.neg_apply]
      exact Submodule.neg_mem _ (hbr_sym idx b₂.2 (Fin.natAdd r ⟨a₂.1, hlt⟩))
    · have hab : a₂ = b₂ := Fin.ext heq
      subst hab
      rw [mlieBracket_self, Pi.zero_apply]
      exact Submodule.zero_mem _
    · let idx : Fin m := ⟨a₂.1, lt_of_lt_of_le a₂.2 (Nat.le_of_lt_succ k.castSucc.2)⟩
      have ha : partialFrame Z X k.castSucc (Fin.natAdd r a₂) = X idx :=
        partialFrame_castSucc_natAdd Z X k a₂
      have hb : partialFrame Z X k.castSucc (Fin.natAdd r b₂) =
          partialFrame Z X idx.castSucc (Fin.natAdd r ⟨b₂.1, hgt⟩) := by
        rw [partialFrame_castSucc_natAdd, partialFrame_castSucc_natAdd]
      rw [ha, hb]
      exact hbr_sym idx a₂.2 (Fin.natAdd r ⟨b₂.1, hgt⟩)

private theorem twoForm_apply_add_left {beta : SmoothForm I M ℝ 2} {x : M}
    (u₁ u₂ v : TangentSpace I x) :
    beta.1 x ![u₁ + u₂, v] = beta.1 x ![u₁, v] + beta.1 x ![u₂, v] := by
  have hupd : (![u₁ + u₂, v] : Fin 2 → TangentSpace I x) =
      Function.update ![u₁, v] 0 (u₁ + u₂) := by
    ext j; fin_cases j <;> rfl
  have h0 : Function.update (![u₁, v] : Fin 2 → TangentSpace I x) 0 u₁ = ![u₁, v] := by
    ext j; fin_cases j <;> rfl
  have h1 : Function.update (![u₁, v] : Fin 2 → TangentSpace I x) 0 u₂ = ![u₂, v] := by
    ext j; fin_cases j <;> rfl
  have h := (beta.1 x).map_update_add ![u₁, v] 0 u₁ u₂
  rw [← hupd, h0, h1] at h
  exact h

private theorem twoForm_apply_add_right {beta : SmoothForm I M ℝ 2} {x : M}
    (u v₁ v₂ : TangentSpace I x) :
    beta.1 x ![u, v₁ + v₂] = beta.1 x ![u, v₁] + beta.1 x ![u, v₂] := by
  have hupd : (![u, v₁ + v₂] : Fin 2 → TangentSpace I x) =
      Function.update ![u, v₁] 1 (v₁ + v₂) := by
    ext j; fin_cases j <;> rfl
  have h0 : Function.update (![u, v₁] : Fin 2 → TangentSpace I x) 1 v₁ = ![u, v₁] := by
    ext j; fin_cases j <;> rfl
  have h1 : Function.update (![u, v₁] : Fin 2 → TangentSpace I x) 1 v₂ = ![u, v₂] := by
    ext j; fin_cases j <;> rfl
  have h := (beta.1 x).map_update_add ![u, v₁] 1 v₁ v₂
  rw [← hupd, h0, h1] at h
  exact h

private theorem twoForm_apply_smul_left {beta : SmoothForm I M ℝ 2} {x : M}
    (c : ℝ) (u v : TangentSpace I x) :
    beta.1 x ![c • u, v] = c * beta.1 x ![u, v] := by
  have hupd : (![c • u, v] : Fin 2 → TangentSpace I x) =
      Function.update ![u, v] 0 (c • u) := by
    ext j; fin_cases j <;> rfl
  have h0 : Function.update (![u, v] : Fin 2 → TangentSpace I x) 0 u = ![u, v] := by
    ext j; fin_cases j <;> rfl
  have h := (beta.1 x).map_update_smul ![u, v] 0 c u
  rw [← hupd, h0] at h
  exact h

private theorem twoForm_apply_smul_right {beta : SmoothForm I M ℝ 2} {x : M}
    (c : ℝ) (u v : TangentSpace I x) :
    beta.1 x ![u, c • v] = c * beta.1 x ![u, v] := by
  have hupd : (![u, c • v] : Fin 2 → TangentSpace I x) =
      Function.update ![u, v] 1 (c • v) := by
    ext j; fin_cases j <;> rfl
  have h0 : Function.update (![u, v] : Fin 2 → TangentSpace I x) 1 v = ![u, v] := by
    ext j; fin_cases j <;> rfl
  have h := (beta.1 x).map_update_smul ![u, v] 1 c v
  rw [← hupd, h0] at h
  exact h

private theorem twoForm_apply_zero_left {beta : SmoothForm I M ℝ 2} {x : M}
    (v : TangentSpace I x) :
    beta.1 x ![0, v] = 0 := by
  have h := twoForm_apply_smul_left (beta := beta) (x := x) 0 0 v
  simpa using h

private theorem twoForm_apply_zero_right {beta : SmoothForm I M ℝ 2} {x : M}
    (u : TangentSpace I x) :
    beta.1 x ![u, 0] = 0 := by
  have h := twoForm_apply_smul_right (beta := beta) (x := x) 0 u 0
  simpa using h

private theorem twoForm_apply_swap {beta : SmoothForm I M ℝ 2} {x : M}
    (u v : TangentSpace I x) :
    beta.1 x ![u, v] = -beta.1 x ![v, u] := by
  have h := (beta.1 x).map_swap ![v, u] Fin.zero_ne_one
  have heq : ((![v, u] : Fin 2 → TangentSpace I x) ∘ Equiv.swap 0 1) = ![u, v] := by
    ext j; fin_cases j <;> rfl
  rw [heq] at h
  exact h

private theorem twoForm_apply_sum_left {ι : Type*} (s : Finset ι) (beta : SmoothForm I M ℝ 2)
    (x : M) (u : ι → TangentSpace I x) (v : TangentSpace I x) :
    beta.1 x ![∑ a ∈ s, u a, v] = ∑ a ∈ s, beta.1 x ![u a, v] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [twoForm_apply_zero_left]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, twoForm_apply_add_left, ih]

private theorem twoForm_apply_sum_right {ι : Type*} (s : Finset ι) (beta : SmoothForm I M ℝ 2)
    (x : M) (u : TangentSpace I x) (v : ι → TangentSpace I x) :
    beta.1 x ![u, ∑ b ∈ s, v b] = ∑ b ∈ s, beta.1 x ![u, v b] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [twoForm_apply_zero_right]
  | insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, twoForm_apply_add_right, ih]

private theorem finset_sum_smoothForm_apply_sec32 {ι : Type*} {d : ℕ}
    (s : Finset ι) (F : ι → SmoothForm I M ℝ d) (x : M) :
    (∑ a ∈ s, F a).1 x = ∑ a ∈ s, (F a).1 x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothForm.add_toRoughForm,
        Pi.add_apply, ih]

/-- Remark 3.2: given an involutive distribution $\mathcal{Z}$, a $\mathcal{C}^\infty$-structure
`X` for $\mathcal{Z}$, and a nowhere-vanishing determinant $\Delta = \det_{\Omega}(Z, X)$ for an
$(r+m)$-form $\Omega$ on a manifold of dimension $r + m$, the normalized 1-forms
`normalizedOneForm Omega Z X hdet` form a $\mathcal{C}^\infty$-structure of 1-forms that is dually
$\mathcal{Z}$-related to `X`. -/
theorem normalizedOneForm_areDuallyZRelated [FiniteDimensional ℝ E] {r m : ℕ}
    (hr : Module.finrank ℝ E = r + m)
    {Omega : SmoothForm I M ℝ (r + m)} {Z : Fin r → SmoothVF I M} {X : Fin m → SmoothVF I M}
    {hdet : ∀ x : M, frameDet Omega Z X x ≠ 0}
    (hinv : IsInvolutiveDistribution I (spanDistribution Z))
    (hX : IsCInfStructure Z X) :
    AreDuallyZRelated Z X (normalizedOneForm Omega Z X hdet) := by
  let sigma := normalizedOneForm Omega Z X hdet
  obtain ⟨hZ0, hdual⟩ := normalizedOneForm_duality Omega Z X hdet
  have hli_frame : ∀ x : M, LinearIndependent ℝ (fun j : Fin (r + m) ↦ Fin.append Z X j x) :=
    fun x ↦ linearIndependent_of_frameDet_ne_zero Omega Z X (hdet x)
  have hspan_top : ∀ x : M,
      Submodule.span ℝ (Set.range (fun j : Fin (r + m) ↦ Fin.append Z X j x)) = ⊤ := by
    intro x
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card (hli_frame x), Fintype.card_fin]
    exact hr.symm
  have hsigma_li : ∀ x : M, LinearIndependent ℝ (fun j : Fin m ↦ (sigma j).1 x) := by
    intro x
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hev : (∑ j : Fin m, c j • (sigma j).1 x) ![X i x] = 0 := by
      rw [hc]
      rfl
    rw [ContinuousAlternatingMap.sum_apply] at hev
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hev
    have hsum : ∑ j : Fin m, c j * (sigma j).1 x ![X i x] = c i := by
      rw [Finset.sum_eq_single i]
      · have hii := hdual i i x
        rw [contractOneForm_apply] at hii
        simp only [↓reduceIte] at hii
        rw [hii, mul_one]
      · intro j _ hji
        have hij : i ≠ j := Ne.symm hji
        have hij' := hdual i j x
        rw [contractOneForm_apply] at hij'
        simp only [hij, ↓reduceIte] at hij'
        rw [hij', mul_zero]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    linarith
  have hchar_k : ∀ (k : Fin (m + 1)) (x : M),
      characteristicDistribution (tailForms sigma k) x =
        spanDistribution (partialFrame Z X k) x := by
    intro k x
    apply le_antisymm
    · intro v hv
      rw [mem_characteristicDistribution_iff] at hv
      have hv_top :
          v ∈ Submodule.span ℝ (Set.range (fun j : Fin (r + m) ↦ Fin.append Z X j x)) :=
        (hspan_top x).symm ▸ Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hv_top
      obtain ⟨coeff, hcoeff⟩ := hv_top
      have hvan : ∀ j : Fin m, k.1 ≤ j.1 → coeff (Fin.natAdd r j) = 0 := by
        intro j hkj
        have h0 := hv ⟨j.1 - k.1, by omega⟩
        have hidx : (⟨k.1 + (j.1 - k.1), by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
        rw [tailForms_eval, hidx] at h0
        rw [← hcoeff, oneForm_apply_sum] at h0
        rw [Fin.sum_univ_add] at h0
        have hZ_sum : ∑ a : Fin r, (sigma j).1 x ![coeff (Fin.castAdd m a) •
            Fin.append Z X (Fin.castAdd m a) x] = 0 := by
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          rw [oneForm_apply_smul]
          have hZa : Fin.append Z X (Fin.castAdd m a) x = Z a x := by simp [Fin.append_left]
          rw [hZa]
          have h0a := hZ0 a j x
          rw [contractOneForm_apply] at h0a
          rw [h0a, mul_zero]
        have hX_sum : ∑ b : Fin m, (sigma j).1 x ![coeff (Fin.natAdd r b) •
            Fin.append Z X (Fin.natAdd r b) x] = coeff (Fin.natAdd r j) := by
          rw [Finset.sum_eq_single j]
          · rw [oneForm_apply_smul]
            have hXj : Fin.append Z X (Fin.natAdd r j) x = X j x := by simp [Fin.append_right]
            rw [hXj]
            have hjj := hdual j j x
            rw [contractOneForm_apply] at hjj
            simp only [↓reduceIte] at hjj
            rw [hjj, mul_one]
          · intro b _ hbj
            rw [oneForm_apply_smul]
            have hXb : Fin.append Z X (Fin.natAdd r b) x = X b x := by simp [Fin.append_right]
            rw [hXb]
            have hbj' := hdual b j x
            rw [contractOneForm_apply] at hbj'
            simp only [hbj, ↓reduceIte] at hbj'
            rw [hbj', mul_zero]
          · intro hj; exact False.elim (hj (Finset.mem_univ j))
        rw [hZ_sum, hX_sum, zero_add] at h0
        exact h0
      rw [mem_spanDistribution_iff]
      refine ⟨Fin.append (fun a : Fin r ↦ coeff (Fin.castAdd m a))
        (fun b : Fin k.1 ↦ coeff (Fin.natAdd r ⟨b.1, lt_of_lt_of_le b.2 (Nat.le_of_lt_succ k.2)⟩)),
        ?_⟩
      rw [Fin.sum_univ_add, ← hcoeff, Fin.sum_univ_add]
      have h1 : ∑ a : Fin r,
          Fin.append (fun a : Fin r ↦ coeff (Fin.castAdd m a))
            (fun b : Fin k.1 ↦
              coeff (Fin.natAdd r ⟨b.1, lt_of_lt_of_le b.2 (Nat.le_of_lt_succ k.2)⟩))
            (Fin.castAdd k.1 a) •
          partialFrame Z X k (Fin.castAdd k.1 a) x =
          ∑ a : Fin r, coeff (Fin.castAdd m a) • Fin.append Z X (Fin.castAdd m a) x := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Fin.append_left, partialFrame_castAdd, Fin.append_left]
      have h2 : ∑ b : Fin k.1,
          Fin.append (fun a : Fin r ↦ coeff (Fin.castAdd m a))
            (fun b : Fin k.1 ↦
              coeff (Fin.natAdd r ⟨b.1, lt_of_lt_of_le b.2 (Nat.le_of_lt_succ k.2)⟩))
            (Fin.natAdd r b) •
          partialFrame Z X k (Fin.natAdd r b) x =
          ∑ b : Fin m, coeff (Fin.natAdd r b) • Fin.append Z X (Fin.natAdd r b) x := by
        have hm_split : m = k.1 + (m - k.1) := by have := k.2; omega
        let e_fin : Fin (k.1 + (m - k.1)) ≃ Fin m := finCongr hm_split.symm
        rw [← Equiv.sum_comp e_fin (fun b : Fin m ↦ coeff (Fin.natAdd r b) •
          Fin.append Z X (Fin.natAdd r b) x), Fin.sum_univ_add]
        have htail0 : ∑ b : Fin (m - k.1),
            coeff (Fin.natAdd r (e_fin (Fin.natAdd k.1 b))) •
              Fin.append Z X (Fin.natAdd r (e_fin (Fin.natAdd k.1 b))) x = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hkj : k.1 ≤ (e_fin (Fin.natAdd k.1 b)).1 := by
            simp [e_fin, Fin.natAdd]
          rw [hvan _ hkj, zero_smul]
        rw [htail0, add_zero]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hb_eq : e_fin (Fin.castAdd (m - k.1) b) =
            ⟨b.1, lt_of_lt_of_le b.2 (Nat.le_of_lt_succ k.2)⟩ := by
          ext; simp [e_fin]
        rw [hb_eq, Fin.append_right, partialFrame_natAdd, Fin.append_right]
      rw [h1, h2]
    · refine spanDistribution_le_characteristicDistribution _ _ (fun j ↦ ?_) x
      rw [mem_annihilatorForms_iff]
      intro a y
      refine Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) a
      · have hpa : partialFrame Z X k (Fin.castAdd k.1 b) y = Z b y := by
          rw [partialFrame_castAdd]
        rw [hpa]
        have h0 := hZ0 b ⟨k.1 + j.1, by omega⟩ y
        rwa [contractOneForm_apply] at h0
      · have hpa : partialFrame Z X k (Fin.natAdd r b) y =
            X ⟨b.1, lt_of_lt_of_le b.2 (Nat.le_of_lt_succ k.2)⟩ y := by
          rw [partialFrame_natAdd]
        rw [hpa]
        have hne : (⟨b.1, lt_of_lt_of_le b.2 (Nat.le_of_lt_succ k.2)⟩ : Fin m) ≠
            ⟨k.1 + j.1, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        have h0 := hdual ⟨b.1, lt_of_lt_of_le b.2 (Nat.le_of_lt_succ k.2)⟩
          ⟨k.1 + j.1, by omega⟩ y
        rw [contractOneForm_apply] at h0
        simp only [hne, ↓reduceIte] at h0
        exact h0
  have hchar0 :
      ∀ x : M, characteristicDistribution (tailForms sigma 0) x = spanDistribution Z x := by
    intro x
    rw [hchar_k 0 x, spanDistribution_partialFrame_zero]
  have hdiff : ∀ k : Fin m, IsDifferentiallyClosedPfaffian (tailForms sigma k.castSucc) := by
    intro k idx
    let i : Fin m := ⟨k.castSucc.1 + idx.1, by simp; omega⟩
    let beta : SmoothForm I M ℝ 2 := mextDerivₗ I 1 (sigma i)
    let theta : Fin (m - k.castSucc.1) → SmoothForm I M ℝ 1 := fun j ↦
      -(beta.interior (X ⟨k.castSucc.1 + j.1, by simp; omega⟩)) +
        ((1 / 2 : ℝ) • ∑ l : Fin (m - k.castSucc.1),
          (contractOneForm (X ⟨k.castSucc.1 + l.1, by simp; omega⟩)
            (beta.interior (X ⟨k.castSucc.1 + j.1, by simp; omega⟩))) •
              tailForms sigma k.castSucc l)
    refine ⟨theta, fun x ↦ ?_⟩
    have hbeta_frame : ∀ a b : Fin (r + k.1),
        beta.1 x ![partialFrame Z X k.castSucc a x, partialFrame Z X k.castSucc b x] = 0 := by
      intro a b
      rw [mextDerivₗ_apply, mextDeriv_oneForm_apply_pair_local]
      have hVa : ∀ y : M, (sigma i).1 y ![partialFrame Z X k.castSucc a y] = 0 := by
        intro y
        have ha_mem : partialFrame Z X k.castSucc a y ∈
            spanDistribution (partialFrame Z X k.castSucc) y :=
          generator_mem_spanDistribution (partialFrame Z X k.castSucc) a y
        rw [← hchar_k k.castSucc y, mem_characteristicDistribution_iff] at ha_mem
        simpa only [tailForms_eval, i] using ha_mem idx
      have hVb : ∀ y : M, (sigma i).1 y ![partialFrame Z X k.castSucc b y] = 0 := by
        intro y
        have hb_mem : partialFrame Z X k.castSucc b y ∈
            spanDistribution (partialFrame Z X k.castSucc) y :=
          generator_mem_spanDistribution (partialFrame Z X k.castSucc) b y
        rw [← hchar_k k.castSucc y, mem_characteristicDistribution_iff] at hb_mem
        simpa only [tailForms_eval, i] using hb_mem idx
      have hd1 : mvfderiv I (fun y ↦ (sigma i).1 y ![partialFrame Z X k.castSucc b y]) x
          (partialFrame Z X k.castSucc a x) = 0 := by
        have hfn : (fun y ↦ (sigma i).1 y ![partialFrame Z X k.castSucc b y]) = fun _ ↦ 0 :=
          funext hVb
        rw [hfn]
        change (mfderiv I 𝓘(ℝ) (fun _ : M ↦ (0 : ℝ)) x) (partialFrame Z X k.castSucc a x) = 0
        rw [mfderiv_const]
        rfl
      have hd2 : mvfderiv I (fun y ↦ (sigma i).1 y ![partialFrame Z X k.castSucc a y]) x
          (partialFrame Z X k.castSucc b x) = 0 := by
        have hfn : (fun y ↦ (sigma i).1 y ![partialFrame Z X k.castSucc a y]) = fun _ ↦ 0 :=
          funext hVa
        rw [hfn]
        change (mfderiv I 𝓘(ℝ) (fun _ : M ↦ (0 : ℝ)) x) (partialFrame Z X k.castSucc b x) = 0
        rw [mfderiv_const]
        rfl
      have hbr_mem : mlieBracket I (partialFrame Z X k.castSucc a)
          (partialFrame Z X k.castSucc b) x ∈ spanDistribution (partialFrame Z X k.castSucc) x :=
        mlieBracket_partialFrame_mem hinv hX k a b x
      rw [← hchar_k k.castSucc x, mem_characteristicDistribution_iff] at hbr_mem
      have hbr0 : (sigma i).1 x ![mlieBracket I (partialFrame Z X k.castSucc a)
          (partialFrame Z X k.castSucc b) x] = 0 := by
        simpa only [tailForms_eval, i] using hbr_mem idx
      rw [hd1, hd2, hbr0]
      ring
    have hbeta_span : ∀ u v : TangentSpace I x,
        u ∈ spanDistribution (partialFrame Z X k.castSucc) x →
        v ∈ spanDistribution (partialFrame Z X k.castSucc) x →
        beta.1 x ![u, v] = 0 := by
      intro u v hu hv
      rw [mem_spanDistribution_iff] at hu hv
      obtain ⟨cu, rfl⟩ := hu
      obtain ⟨cv, rfl⟩ := hv
      rw [twoForm_apply_sum_left]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [twoForm_apply_smul_left, twoForm_apply_sum_right]
      have hinner : ∑ b : Fin (r + k.castSucc.1),
          beta.1 x ![partialFrame Z X k.castSucc a x, cv b • partialFrame Z X k.castSucc b x] =
          0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [twoForm_apply_smul_right, hbeta_frame a b, mul_zero]
      rw [hinner, mul_zero]
    ext uv
    have huv : uv = ![uv 0, uv 1] := by ext t; fin_cases t <;> rfl
    rw [huv]
    let u : TangentSpace I x := uv 0
    let v : TangentSpace I x := uv 1
    let Xtail : Fin (m - k.castSucc.1) → SmoothVF I M := fun j ↦
      X ⟨k.castSucc.1 + j.1, by simp; omega⟩
    let u₀ : TangentSpace I x :=
      u - ∑ j : Fin (m - k.castSucc.1), (tailForms sigma k.castSucc j).1 x ![u] • Xtail j x
    let v₀ : TangentSpace I x :=
      v - ∑ j : Fin (m - k.castSucc.1), (tailForms sigma k.castSucc j).1 x ![v] • Xtail j x
    have hu₀_mem : u₀ ∈ spanDistribution (partialFrame Z X k.castSucc) x := by
      rw [← hchar_k k.castSucc x, mem_characteristicDistribution_iff]
      intro a
      rw [oneForm_apply_sub_duality, oneForm_apply_sum, Finset.sum_eq_single a]
      · rw [oneForm_apply_smul_vec]
        have haa := hdual ⟨k.castSucc.1 + a.1, by simp; omega⟩
          ⟨k.castSucc.1 + a.1, by simp; omega⟩ x
        rw [contractOneForm_apply] at haa
        simp only [↓reduceIte] at haa
        change (tailForms sigma k.castSucc a).1 x ![u] -
          (tailForms sigma k.castSucc a).1 x ![u] *
            (sigma ⟨k.castSucc.1 + a.1, by simp; omega⟩).1 x
              ![X ⟨k.castSucc.1 + a.1, by simp; omega⟩ x] = 0
        rw [haa, mul_one, sub_self]
      · intro b _ hba
        rw [oneForm_apply_smul_vec]
        have hne : (⟨k.castSucc.1 + b.1, by simp; omega⟩ : Fin m) ≠
            ⟨k.castSucc.1 + a.1, by simp; omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        have hba' := hdual ⟨k.castSucc.1 + b.1, by simp; omega⟩
          ⟨k.castSucc.1 + a.1, by simp; omega⟩ x
        rw [contractOneForm_apply] at hba'
        simp only [hne, ↓reduceIte] at hba'
        change (tailForms sigma k.castSucc b).1 x ![u] *
          (sigma ⟨k.castSucc.1 + a.1, by simp; omega⟩).1 x
            ![X ⟨k.castSucc.1 + b.1, by simp; omega⟩ x] = 0
        rw [hba', mul_zero]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    have hv₀_mem : v₀ ∈ spanDistribution (partialFrame Z X k.castSucc) x := by
      rw [← hchar_k k.castSucc x, mem_characteristicDistribution_iff]
      intro a
      rw [oneForm_apply_sub_duality, oneForm_apply_sum, Finset.sum_eq_single a]
      · rw [oneForm_apply_smul_vec]
        have haa := hdual ⟨k.castSucc.1 + a.1, by simp; omega⟩
          ⟨k.castSucc.1 + a.1, by simp; omega⟩ x
        rw [contractOneForm_apply] at haa
        simp only [↓reduceIte] at haa
        change (tailForms sigma k.castSucc a).1 x ![v] -
          (tailForms sigma k.castSucc a).1 x ![v] *
            (sigma ⟨k.castSucc.1 + a.1, by simp; omega⟩).1 x
              ![X ⟨k.castSucc.1 + a.1, by simp; omega⟩ x] = 0
        rw [haa, mul_one, sub_self]
      · intro b _ hba
        rw [oneForm_apply_smul_vec]
        have hne : (⟨k.castSucc.1 + b.1, by simp; omega⟩ : Fin m) ≠
            ⟨k.castSucc.1 + a.1, by simp; omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        have hba' := hdual ⟨k.castSucc.1 + b.1, by simp; omega⟩
          ⟨k.castSucc.1 + a.1, by simp; omega⟩ x
        rw [contractOneForm_apply] at hba'
        simp only [hne, ↓reduceIte] at hba'
        change (tailForms sigma k.castSucc b).1 x ![v] *
          (sigma ⟨k.castSucc.1 + a.1, by simp; omega⟩).1 x
            ![X ⟨k.castSucc.1 + b.1, by simp; omega⟩ x] = 0
        rw [hba', mul_zero]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    have hu_eq : u = u₀ + ∑ j : Fin (m - k.castSucc.1),
        (tailForms sigma k.castSucc j).1 x ![u] • Xtail j x := by simp [u₀]
    have hv_eq : v = v₀ + ∑ j : Fin (m - k.castSucc.1),
        (tailForms sigma k.castSucc j).1 x ![v] • Xtail j x := by simp [v₀]
    have hbeta_u₀v₀ : beta.1 x ![u₀, v₀] = 0 := hbeta_span u₀ v₀ hu₀_mem hv₀_mem
    have htheta_apply : ∀ (j : Fin (m - k.castSucc.1)) (w : TangentSpace I x),
        (theta j).1 x ![w] = -beta.1 x ![Xtail j x, w] +
          (1 / 2 : ℝ) * ∑ l : Fin (m - k.castSucc.1),
            beta.1 x ![Xtail j x, Xtail l x] * (tailForms sigma k.castSucc l).1 x ![w] := by
      intro j w
      dsimp only [theta]
      rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
        SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
        SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, SmoothForm.interior_apply, finset_sum_smoothForm_apply_sec32,
        ContinuousAlternatingMap.sum_apply]
      have hvec : Matrix.vecCons (Xtail j x) ![w] = ![Xtail j x, w] := by
        ext t; fin_cases t <;> rfl
      rw [hvec]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [SmoothForm.smul_contMDiffMap_apply, smul_eq_mul, contractOneForm_apply,
        SmoothForm.interior_apply]
    have hrhs_eval : (∑ j : Fin (m - k.castSucc.1),
          RoughForm.wedge (theta j).1 (tailForms sigma k.castSucc j).1 x) ![u, v] =
        ∑ j : Fin (m - k.castSucc.1),
          ((theta j).1 x ![u] * (tailForms sigma k.castSucc j).1 x ![v] -
            (theta j).1 x ![v] * (tailForms sigma k.castSucc j).1 x ![u]) := by
      rw [ContinuousAlternatingMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RoughForm.wedge_apply_one_one]
    have hlhs : (mextDeriv (tailForms sigma k.castSucc idx).1 x) ![u, v] = beta.1 x ![u, v] := by
      dsimp only [beta]
      rw [mextDerivₗ_apply, tailForms_eval]
    rw [hlhs, hrhs_eval]
    have hbeta_lhs : beta.1 x ![u, v] =
        ∑ j : Fin (m - k.castSucc.1),
          (tailForms sigma k.castSucc j).1 x ![v] * beta.1 x ![u₀, Xtail j x] +
        ∑ j : Fin (m - k.castSucc.1),
          (tailForms sigma k.castSucc j).1 x ![u] * beta.1 x ![Xtail j x, v₀] +
        ∑ j : Fin (m - k.castSucc.1), ∑ l : Fin (m - k.castSucc.1),
          (tailForms sigma k.castSucc j).1 x ![u] * (tailForms sigma k.castSucc l).1 x ![v] *
            beta.1 x ![Xtail j x, Xtail l x] := by
      conv_lhs => rw [hu_eq, hv_eq]
      rw [twoForm_apply_add_left, twoForm_apply_add_right, twoForm_apply_add_right,
        hbeta_u₀v₀, zero_add, twoForm_apply_sum_right, twoForm_apply_sum_left,
        twoForm_apply_sum_left, ← add_assoc]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [twoForm_apply_smul_right]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [twoForm_apply_smul_left]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [twoForm_apply_smul_left, twoForm_apply_sum_right, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [twoForm_apply_smul_right]
        ring
    have hfirst_u : ∑ j : Fin (m - k.castSucc.1),
        (-beta.1 x ![Xtail j x, u]) * (tailForms sigma k.castSucc j).1 x ![v] =
        ∑ j : Fin (m - k.castSucc.1),
          (tailForms sigma k.castSucc j).1 x ![v] * beta.1 x ![u₀, Xtail j x] +
        ∑ j : Fin (m - k.castSucc.1), ∑ l : Fin (m - k.castSucc.1),
          (tailForms sigma k.castSucc j).1 x ![u] * (tailForms sigma k.castSucc l).1 x ![v] *
            beta.1 x ![Xtail j x, Xtail l x] := by
      have hterm : ∀ j : Fin (m - k.castSucc.1),
          (-beta.1 x ![Xtail j x, u]) * (tailForms sigma k.castSucc j).1 x ![v] =
            (tailForms sigma k.castSucc j).1 x ![v] * beta.1 x ![u₀, Xtail j x] +
            ∑ l : Fin (m - k.castSucc.1),
              (tailForms sigma k.castSucc l).1 x ![u] * (tailForms sigma k.castSucc j).1 x ![v] *
                beta.1 x ![Xtail l x, Xtail j x] := by
        intro j
        conv_lhs => rw [hu_eq]
        rw [twoForm_apply_add_right, twoForm_apply_sum_right]
        have hu₀_swap : -beta.1 x ![Xtail j x, u₀] = beta.1 x ![u₀, Xtail j x] := by
          rw [twoForm_apply_swap (Xtail j x) u₀, neg_neg]
        have hsum_swap : -∑ l : Fin (m - k.castSucc.1),
            beta.1 x ![Xtail j x, (tailForms sigma k.castSucc l).1 x ![u] • Xtail l x] =
            ∑ l : Fin (m - k.castSucc.1),
              (tailForms sigma k.castSucc l).1 x ![u] * beta.1 x ![Xtail l x, Xtail j x] := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [twoForm_apply_smul_right, twoForm_apply_swap (Xtail l x) (Xtail j x)]
          ring
        rw [neg_add, hu₀_swap, add_mul, hsum_swap, Finset.sum_mul]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun l _ ↦ ?_
          ring
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_comm]
    have hfirst_v : ∑ j : Fin (m - k.castSucc.1),
        (-beta.1 x ![Xtail j x, v]) * (tailForms sigma k.castSucc j).1 x ![u] =
        -∑ j : Fin (m - k.castSucc.1),
          (tailForms sigma k.castSucc j).1 x ![u] * beta.1 x ![Xtail j x, v₀] -
        ∑ j : Fin (m - k.castSucc.1), ∑ l : Fin (m - k.castSucc.1),
          (tailForms sigma k.castSucc j).1 x ![u] * (tailForms sigma k.castSucc l).1 x ![v] *
            beta.1 x ![Xtail j x, Xtail l x] := by
      have hterm : ∀ j : Fin (m - k.castSucc.1),
          (-beta.1 x ![Xtail j x, v]) * (tailForms sigma k.castSucc j).1 x ![u] =
            -((tailForms sigma k.castSucc j).1 x ![u] * beta.1 x ![Xtail j x, v₀]) -
            ∑ l : Fin (m - k.castSucc.1),
              (tailForms sigma k.castSucc j).1 x ![u] * (tailForms sigma k.castSucc l).1 x ![v] *
                beta.1 x ![Xtail j x, Xtail l x] := by
        intro j
        conv_lhs => rw [hv_eq]
        rw [twoForm_apply_add_right, twoForm_apply_sum_right]
        have hsum_l : ∑ l : Fin (m - k.castSucc.1),
            beta.1 x ![Xtail j x, (tailForms sigma k.castSucc l).1 x ![v] • Xtail l x] =
            ∑ l : Fin (m - k.castSucc.1),
              (tailForms sigma k.castSucc l).1 x ![v] * beta.1 x ![Xtail j x, Xtail l x] := by
          refine Finset.sum_congr rfl fun l _ ↦ twoForm_apply_smul_right _ _ _
        rw [hsum_l, neg_add, add_mul, neg_mul, neg_mul, Finset.sum_mul, ← sub_eq_add_neg]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun l _ ↦ ?_
          ring
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have hcorr_eq :
        ∑ j : Fin (m - k.castSucc.1),
          (((1 / 2 : ℝ) * ∑ l : Fin (m - k.castSucc.1),
            beta.1 x ![Xtail j x, Xtail l x] * (tailForms sigma k.castSucc l).1 x ![u]) *
              (tailForms sigma k.castSucc j).1 x ![v] -
          ((1 / 2 : ℝ) * ∑ l : Fin (m - k.castSucc.1),
            beta.1 x ![Xtail j x, Xtail l x] * (tailForms sigma k.castSucc l).1 x ![v]) *
              (tailForms sigma k.castSucc j).1 x ![u]) =
        -∑ j : Fin (m - k.castSucc.1), ∑ l : Fin (m - k.castSucc.1),
          (tailForms sigma k.castSucc j).1 x ![u] * (tailForms sigma k.castSucc l).1 x ![v] *
            beta.1 x ![Xtail j x, Xtail l x] := by
      rw [Finset.sum_sub_distrib]
      have ha : ∑ j : Fin (m - k.castSucc.1),
          ((1 / 2 : ℝ) * ∑ l : Fin (m - k.castSucc.1),
            beta.1 x ![Xtail j x, Xtail l x] * (tailForms sigma k.castSucc l).1 x ![u]) *
              (tailForms sigma k.castSucc j).1 x ![v] =
          -(1 / 2 : ℝ) * ∑ j : Fin (m - k.castSucc.1), ∑ l : Fin (m - k.castSucc.1),
            (tailForms sigma k.castSucc j).1 x ![u] * (tailForms sigma k.castSucc l).1 x ![v] *
              beta.1 x ![Xtail j x, Xtail l x] := by
        rw [Finset.mul_sum]
        calc
          ∑ j : Fin (m - k.castSucc.1),
              ((1 / 2 : ℝ) * ∑ l : Fin (m - k.castSucc.1),
                beta.1 x ![Xtail j x, Xtail l x] * (tailForms sigma k.castSucc l).1 x ![u]) *
                  (tailForms sigma k.castSucc j).1 x ![v]
              = ∑ j : Fin (m - k.castSucc.1), ∑ l : Fin (m - k.castSucc.1),
                  -(1 / 2 : ℝ) * ((tailForms sigma k.castSucc l).1 x ![u] *
                    (tailForms sigma k.castSucc j).1 x ![v] *
                      beta.1 x ![Xtail l x, Xtail j x]) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                rw [twoForm_apply_swap (Xtail l x) (Xtail j x)]
                ring
          _ = ∑ l : Fin (m - k.castSucc.1), ∑ j : Fin (m - k.castSucc.1),
                -(1 / 2 : ℝ) * ((tailForms sigma k.castSucc l).1 x ![u] *
                  (tailForms sigma k.castSucc j).1 x ![v] *
                    beta.1 x ![Xtail l x, Xtail j x]) := Finset.sum_comm
          _ = ∑ j : Fin (m - k.castSucc.1),
                -(1 / 2 : ℝ) * ∑ l : Fin (m - k.castSucc.1),
                  (tailForms sigma k.castSucc j).1 x ![u] *
                    (tailForms sigma k.castSucc l).1 x ![v] *
                    beta.1 x ![Xtail j x, Xtail l x] := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.mul_sum]
      have hb : ∑ j : Fin (m - k.castSucc.1),
          ((1 / 2 : ℝ) * ∑ l : Fin (m - k.castSucc.1),
            beta.1 x ![Xtail j x, Xtail l x] * (tailForms sigma k.castSucc l).1 x ![v]) *
              (tailForms sigma k.castSucc j).1 x ![u] =
          (1 / 2 : ℝ) * ∑ j : Fin (m - k.castSucc.1), ∑ l : Fin (m - k.castSucc.1),
            (tailForms sigma k.castSucc j).1 x ![u] * (tailForms sigma k.castSucc l).1 x ![v] *
              beta.1 x ![Xtail j x, Xtail l x] := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      rw [ha, hb]
      ring
    have hrhs_split :
        ∑ j : Fin (m - k.castSucc.1),
          ((theta j).1 x ![u] * (tailForms sigma k.castSucc j).1 x ![v] -
            (theta j).1 x ![v] * (tailForms sigma k.castSucc j).1 x ![u]) =
        (∑ j : Fin (m - k.castSucc.1),
          (-beta.1 x ![Xtail j x, u]) * (tailForms sigma k.castSucc j).1 x ![v]) -
        (∑ j : Fin (m - k.castSucc.1),
          (-beta.1 x ![Xtail j x, v]) * (tailForms sigma k.castSucc j).1 x ![u]) +
        ∑ j : Fin (m - k.castSucc.1),
          (((1 / 2 : ℝ) * ∑ l : Fin (m - k.castSucc.1),
            beta.1 x ![Xtail j x, Xtail l x] * (tailForms sigma k.castSucc l).1 x ![u]) *
              (tailForms sigma k.castSucc j).1 x ![v] -
          ((1 / 2 : ℝ) * ∑ l : Fin (m - k.castSucc.1),
            beta.1 x ![Xtail j x, Xtail l x] * (tailForms sigma k.castSucc l).1 x ![v]) *
              (tailForms sigma k.castSucc j).1 x ![u]) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [htheta_apply j u, htheta_apply j v]
      ring
    rw [hrhs_split, hfirst_u, hfirst_v, hcorr_eq, hbeta_lhs]
    ring
  refine ⟨⟨hX, ⟨hsigma_li, hchar0, hdiff⟩, fun k x ↦ hchar_k k.castSucc x⟩, hdual⟩

end Section3_2_Duality

end Papers.arxiv_2305_07509
