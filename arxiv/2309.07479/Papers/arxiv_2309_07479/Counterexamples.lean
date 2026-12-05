module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younjin Kim, Jihye Kwon, Hyang-Sook Lee,
   "On Ideal Secret-Sharing Schemes for $k$-homogeneous access structures", arXiv:2309.07479,
   https://arxiv.org/abs/2309.07479. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_07479/README.md.
-/

public import Mathlib.Algebra.Field.Shrink
public import Mathlib.Algebra.Ring.Shrink
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2309_07479.AccessStructures
public import Papers.arxiv_2309_07479.ReducedAccessStructures
public import Papers.arxiv_2309_07479.SecretSharing

/-!
# Counterexamples at $k = 2$ in `arXiv:2309.07479v1`

Constructs explicit, compiling counterexamples on genuine vector-space access structures over finite
fields (`ZMod 2`, `ZMod 3`) satisfying every standing and local hypothesis of the paper for the
$k = 2$ boundary failures (`k = 4` counterexamples live in `CounterexamplesK4.lean`):

1. `counterexample_lemma_4_1_k2` & `not_lemma_4_1`: At $k = 2$, $K_2 \sqcup K_2$ on `Fin 4` over
   `ZMod 2` ($\Omega(3, \Gamma) = \{1\}$) is $2$-homogeneous, connected, reduced, vector-space,
   and ideal ($\rho^*(\Gamma) = 1 > 1/2$), satisfies $2 \notin \Omega(3, \Gamma)$ and
   $\{0, 1\} \in \Gamma$, yet $w(\{0, 1, 2\}, \Gamma) = 1 \neq 3$ and $\{2, 3\} \in \Gamma$,
   refuting Lemma 4.1 and the `1 ≤ i, j ≤ s` selection claim in Lemma 4.2's
   proof at $k = 2$.
2. `counterexample_lemma_4_3_k2` & `not_lemma_4_3`: At $k = 2$, $K_3 \sqcup K_2$ on `Fin 5` over
   `ZMod 3` ($\Omega(3, \Gamma) = \{0, 1, 3\}$) is $2$-homogeneous, connected, reduced,
   vector-space, and ideal ($\rho^*(\Gamma) = 1 > 1/2$), satisfies $2 \notin \Omega(3, \Gamma)$,
   $w(\{0, 1, 2\}, \Gamma) = 3$, and $\{3, 4\} \in \Gamma$, yet $\{3, j\}, \{4, j\} \notin \Gamma$
   for all $j \in \{0, 1, 2\}$, refuting Lemma 4.3 at $k = 2$.
3. `counterexample_lemma_4_4_k2` & `not_lemma_4_4`: On the same $K_3 \sqcup K_2$ on `Fin 5` over
   `ZMod 3`, `(0, 1, 2)` and `b = 3` satisfy $2 \notin \Omega(3, \Gamma)$, $\rho^*(\Gamma) = 1 >
   1/2$, $w(\{0, 1, 2\}, \Gamma) = 3$, $\{0, 1, 3\} \in \Gamma$, and $\{1, 2, 3\} \in \Gamma$, yet
   `{0, 3} ∉ Γ` and `induce Γ {0, 1, 2, 3}` is not $(2, 4)$-threshold, refuting Lemma 4.4 at
   $k = 2$.
-/

public section

open Finset SecretSharing

namespace Papers.arxiv_2309_07479

section Helpers

/-- Construct the access structure on `Fin n` induced by a vector-space assignment
`f : Option (Fin n) → (Fin d → K)` over a field `K`. -/
@[expose] noncomputable def vectorSpaceAccessStructure {n d : ℕ} (K : Type*) [Field K]
    (f : Option (Fin n) → (Fin d → K)) : AccessStructure (Fin n) where
  authorized :=
    { A : Finset (Fin n) | f none ∈ Submodule.span K (f '' (some '' (A : Set (Fin n)))) }
  mono' {_ _} hAB hA :=
    Submodule.span_mono (Set.image_mono (Set.image_mono (Finset.coe_subset.mpr hAB))) hA

/-- Definitional unfolding of `vectorSpaceAccessStructure`. -/
lemma vectorSpaceAccessStructure_def {n d : ℕ} (K : Type*) [Field K]
    (f : Option (Fin n) → (Fin d → K)) (A : Finset (Fin n)) :
    (A ∈ vectorSpaceAccessStructure K f) =
      (f none ∈ Submodule.span K (f '' (some '' (A : Set (Fin n))))) := rfl

/-- Membership characterization for `vectorSpaceAccessStructure`. -/
@[simp]
lemma mem_vectorSpaceAccessStructure_iff {n d : ℕ} {K : Type*} [Field K]
    {f : Option (Fin n) → (Fin d → K)} {A : Finset (Fin n)} :
    A ∈ vectorSpaceAccessStructure K f ↔
      f none ∈ Submodule.span K (f '' (some '' (A : Set (Fin n)))) :=
  Iff.rfl

/-- Every nonvanishing assignment `f : Option (Fin n) → (Fin d → K)` over a finite field `K`
yields a vector space access structure. -/
theorem vectorSpaceAccessStructure_isVectorSpace {n d : ℕ} (K : Type*) [Field K] [Finite K]
    (f : Option (Fin n) → (Fin d → K)) (hf : ∀ x, f x ≠ 0) :
    IsVectorSpaceAccessStructure (vectorSpaceAccessStructure K f) := by
  let _ : Fintype K := Fintype.ofFinite K
  let e : Shrink.{0} K ≃+* K := Shrink.ringEquiv.{0} K
  let _ : Fintype (Shrink.{0} K) := Fintype.ofEquiv K e.symm.toEquiv
  let f' : Option (Fin n) → (Fin d → Shrink.{0} K) := fun x i ↦ e.symm (f x i)
  refine ⟨Shrink.{0} K, inferInstance, inferInstance, Fin d → Shrink.{0} K,
    inferInstance, inferInstance, f', ?_, ?_⟩
  · intro x hx
    apply hf x
    ext i
    exact e.symm.injective (by simpa [f'] using congrFun hx i)
  · intro A
    rw [mem_vectorSpaceAccessStructure_iff]
    constructor
    · intro hA
      have hlift : ∀ v ∈ Submodule.span K (f '' (some '' (A : Set (Fin n)))),
          (fun i ↦ e.symm (v i)) ∈
            Submodule.span (Shrink.{0} K) (f' '' (some '' (A : Set (Fin n)))) := by
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨x, hx, rfl⟩
          exact Submodule.subset_span ⟨x, hx, rfl⟩
        · have h0 : (fun i ↦ e.symm ((0 : Fin d → K) i)) = 0 := funext fun _ ↦ map_zero e.symm
          rw [h0]
          exact Submodule.zero_mem _
        · intro u w _ _ hu hw
          have hadd : (fun i ↦ e.symm ((u + w) i)) =
              (fun i ↦ e.symm (u i)) + (fun i ↦ e.symm (w i)) :=
            funext fun _ ↦ map_add e.symm _ _
          rw [hadd]
          exact Submodule.add_mem _ hu hw
        · intro c u _ hu
          have hsmul : (fun i ↦ e.symm ((c • u) i)) = (e.symm c) • (fun i ↦ e.symm (u i)) :=
            funext fun _ ↦ map_mul e.symm _ _
          rw [hsmul]
          exact Submodule.smul_mem _ (e.symm c) hu
      exact hlift (f none) hA
    · intro hA'
      have hlift : ∀ w ∈ Submodule.span (Shrink.{0} K) (f' '' (some '' (A : Set (Fin n)))),
          (fun i ↦ e (w i)) ∈ Submodule.span K (f '' (some '' (A : Set (Fin n)))) := by
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨x, hx, rfl⟩
          refine Submodule.subset_span ⟨x, hx, ?_⟩
          ext i
          simp [f']
        · have h0 : (fun i ↦ e ((0 : Fin d → Shrink.{0} K) i)) = 0 :=
            funext fun _ ↦ map_zero e
          rw [h0]
          exact Submodule.zero_mem _
        · intro u v _ _ hu hv
          have hadd : (fun i ↦ e ((u + v) i)) = (fun i ↦ e (u i)) + (fun i ↦ e (v i)) :=
            funext fun _ ↦ map_add e _ _
          rw [hadd]
          exact Submodule.add_mem _ hu hv
        · intro c u _ hu
          have hsmul : (fun i ↦ e ((c • u) i)) = (e c) • (fun i ↦ e (u i)) :=
            funext fun _ ↦ map_mul e _ _
          rw [hsmul]
          exact Submodule.smul_mem _ (e c) hu
      have hres := hlift (f' none) hA'
      simpa [f'] using hres

/-- Certify membership `A ∈ vectorSpaceAccessStructure K f` from an explicit
linear combination $\sum_{p \in A} c_p f(p) = f(D)$. -/
lemma mem_vectorSpaceAccessStructure_of_coeffs {n d : ℕ} {K : Type*} [Field K]
    {f : Option (Fin n) → (Fin d → K)} {A : Finset (Fin n)}
    (c : Fin n → K) (hc : ∑ p ∈ A, c p • f (some p) = f none) :
    A ∈ vectorSpaceAccessStructure K f := by
  rw [mem_vectorSpaceAccessStructure_iff, ← hc]
  refine Submodule.sum_mem _ fun p hp ↦ ?_
  refine Submodule.smul_mem _ (c p) (Submodule.subset_span ?_)
  exact ⟨some p, ⟨p, hp, rfl⟩, rfl⟩

/-- Certify non-membership `A ∉ vectorSpaceAccessStructure K f` from a dual
functional $w \in K^d$ satisfying $\langle w, f(D) \rangle \neq 0$ and
$\langle w, f(p) \rangle = 0$ for all $p \in A$. -/
lemma notMem_vectorSpaceAccessStructure_of_dual {n d : ℕ} {K : Type*} [Field K]
    {f : Option (Fin n) → (Fin d → K)} {A : Finset (Fin n)}
    (w : Fin d → K) (hD : ∑ i : Fin d, w i * f none i ≠ 0)
    (hA : ∀ p ∈ A, ∑ i : Fin d, w i * f (some p) i = 0) :
    A ∉ vectorSpaceAccessStructure K f := by
  rw [mem_vectorSpaceAccessStructure_iff]
  intro hmem
  apply hD
  refine Submodule.span_induction (p := fun v _ ↦ ∑ i : Fin d, w i * v i = 0) ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact hA p hp
  · simp
  · intro u v _ _ hu hv
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu, hv, add_zero]
  · intro a u _ hu
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      ∑ i : Fin d, w i * (a * u i) = a * ∑ i : Fin d, w i * u i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by rw [hu, mul_zero]

/-- Characterize `Γ.minimalAuthorized` from an antichain `gens` generating `Γ`. -/
lemma minimalAuthorized_eq_of_generators {n : ℕ} (Γ : AccessStructure (Fin n))
    (gens : Finset (Finset (Fin n)))
    (hqual : ∀ M ∈ gens, M ∈ Γ)
    (hgen : ∀ A : Finset (Fin n), A ∈ Γ → ∃ M ∈ gens, M ⊆ A)
    (hanti : ∀ M₁ ∈ gens, ∀ M₂ ∈ gens, M₁ ⊆ M₂ → M₁ = M₂) :
    Γ.minimalAuthorized = gens := by
  ext A
  rw [AccessStructure.mem_minimalAuthorized, AccessStructure.isMinimalAuthorized_iff]
  constructor
  · rintro ⟨hA, hmin⟩
    obtain ⟨M, hMg, hMA⟩ := hgen A hA
    by_cases hEq : M = A
    · exact hEq ▸ hMg
    · exact absurd (hqual M hMg) (hmin M (Finset.ssubset_iff_subset_ne.mpr ⟨hMA, hEq⟩))
  · intro hAg
    refine ⟨hqual A hAg, fun B hBA hBq ↦ ?_⟩
    obtain ⟨M, hMg, hMB⟩ := hgen B hBq
    have hEq := hanti M hMg A hAg (hMB.trans hBA.1)
    exact ne_of_ssubset hBA (Subset.antisymm hBA.1 (hEq ▸ hMB))

/-- Certify `IsReducedAccessStructure Γ` on `Fin n` from `Γ.minimalAuthorized = gens` by checking
that every pair of distinct participants either shares a minimal authorized set or is separated by
swapping into a minimal authorized set. -/
lemma isReducedAccessStructure_of_minimalAuthorized {n : ℕ} (Γ : AccessStructure (Fin n))
    (gens : Finset (Finset (Fin n))) (hmin : Γ.minimalAuthorized = gens)
    (hsep : ∀ a b : Fin n, a ≠ b →
      (∃ M ∈ gens, a ∈ M ∧ b ∈ M) ∨
      (∃ M ∈ gens, a ∈ M ∧ b ∉ M ∧ insert b (M.erase a) ∉ gens) ∨
      (∃ M ∈ gens, b ∈ M ∧ a ∉ M ∧ insert a (M.erase b) ∉ gens)) :
    IsReducedAccessStructure Γ := by
  intro a b hab
  rcases hab with rfl | ⟨hne, hno, hswap⟩
  · rfl
  · rcases hsep a b hne with ⟨M, hMg, haM, hbM⟩ | ⟨M, hMg, haM, hbM, hnot⟩ |
        ⟨M, hMg, hbM, haM, hnot⟩
    · exact absurd ⟨haM, hbM⟩ (hno M (hmin ▸ hMg))
    · have ha_er : a ∉ M.erase a := notMem_erase a M
      have hb_er : b ∉ M.erase a := fun h ↦ hbM (mem_of_mem_erase h)
      have h1 := (hswap (M.erase a) ha_er hb_er).mp (by rw [hmin, insert_erase haM]; exact hMg)
      rw [hmin] at h1
      exact absurd h1 hnot
    · have ha_er : a ∉ M.erase b := fun h ↦ haM (mem_of_mem_erase h)
      have hb_er : b ∉ M.erase b := notMem_erase b M
      have h1 := (hswap (M.erase b) ha_er hb_er).mpr (by rw [hmin, insert_erase hbM]; exact hMg)
      rw [hmin] at h1
      exact absurd h1 hnot

end Helpers

section CounterexampleLemma41

/-- Vector-space assignment over `ZMod 2` in $\mathbb{F}_2^3$ realizing $K_2 \sqcup K_2$ on `Fin 4`:
minimal authorized subsets are `{0, 1}` and `{2, 3}`. -/
@[expose] def fK2DisjointK2 : Option (Fin 4) → (Fin 3 → ZMod 2)
  | none => ![1, 0, 0]
  | some 0 => ![0, 1, 0]
  | some 1 => ![1, 1, 0]
  | some 2 => ![0, 0, 1]
  | some 3 => ![1, 0, 1]

lemma fK2DisjointK2_ne_zero : ∀ x : Option (Fin 4), fK2DisjointK2 x ≠ 0 := by
  intro x; rcases x with _ | p
  · decide
  · fin_cases p <;> decide

/-- The $2$-homogeneous vector-space access structure $K_2 \sqcup K_2$ on `Fin 4`. -/
@[expose] noncomputable def gammaLemma41 : AccessStructure (Fin 4) :=
  vectorSpaceAccessStructure (ZMod 2) fK2DisjointK2

lemma gammaLemma41_mem_iff (A : Finset (Fin 4)) :
    A ∈ gammaLemma41 ↔ ({0, 1} : Finset (Fin 4)) ⊆ A ∨ ({2, 3} : Finset (Fin 4)) ⊆ A := by
  constructor
  · intro hA
    by_contra hnone; push Not at hnone
    rcases hnone with ⟨h01, h23⟩
    have h01' : (0 : Fin 4) ∉ A ∨ (1 : Fin 4) ∉ A := by
      by_contra hboth; push Not at hboth
      exact h01 (insert_subset hboth.1 (singleton_subset_iff.mpr hboth.2))
    have h23' : (2 : Fin 4) ∉ A ∨ (3 : Fin 4) ∉ A := by
      by_contra hboth; push Not at hboth
      exact h23 (insert_subset hboth.1 (singleton_subset_iff.mpr hboth.2))
    let w : Fin 3 → ZMod 2 :=
      ![1, if (0 : Fin 4) ∈ A then 0 else 1, if (2 : Fin 4) ∈ A then 0 else 1]
    refine notMem_vectorSpaceAccessStructure_of_dual w
      (by simp [w, fK2DisjointK2, Fin.sum_univ_three]) ?_ hA
    intro p hp; fin_cases p
    · have : (0 : Fin 4) ∈ A := hp
      simp [w, this, fK2DisjointK2, Fin.sum_univ_three]
    · have h0not : (0 : Fin 4) ∉ A := h01'.resolve_right (not_not.mpr hp)
      have hsum : ∑ i, w i * fK2DisjointK2 (some 1) i = (1 : ZMod 2) + 1 := by
        simp [w, h0not, fK2DisjointK2, Fin.sum_univ_three]
      change ∑ i, w i * fK2DisjointK2 (some 1) i = 0; rw [hsum]; decide
    · have : (2 : Fin 4) ∈ A := hp
      simp [w, this, fK2DisjointK2, Fin.sum_univ_three]
    · have h2not : (2 : Fin 4) ∉ A := h23'.resolve_right (not_not.mpr hp)
      have hsum : ∑ i, w i * fK2DisjointK2 (some 3) i = (1 : ZMod 2) + 1 := by
        simp [w, h2not, fK2DisjointK2, Fin.sum_univ_three]
      change ∑ i, w i * fK2DisjointK2 (some 3) i = 0; rw [hsum]; decide
  · rintro (h01 | h23)
    · exact gammaLemma41.mono h01
        (mem_vectorSpaceAccessStructure_of_coeffs (fun _ ↦ 1) (by decide))
    · exact gammaLemma41.mono h23
        (mem_vectorSpaceAccessStructure_of_coeffs (fun _ ↦ 1) (by decide))

/-- **Counterexample to Lemma 4.1 & Lemma 4.2 proof at
`k = 2`**: `gammaLemma41` is $2$-homogeneous, connected, reduced, vector-space over `ZMod 2`,
ideal with $\rho^*(\Gamma) = 1 > \frac{2-1}{2}$, and satisfies $\Omega(3, \Gamma) = \{1\}$ (so
$2 \notin \Omega(3, \Gamma)$), yet $\{0, 1\} \in \Gamma$, $w(\{0, 1, 2\}, \Gamma) = 1 \neq 3$, and
$\{2, 3\} \in \Gamma$ (refuting Lemma 4.1 and the `1 ≤ i, j ≤ s` selection claim in Lemma 4.2's
proof). -/
theorem counterexample_lemma_4_1_k2 :
    IsKHomogeneous 2 gammaLemma41 ∧
    (∀ p : Fin 4, gammaLemma41.IsEssential p) ∧
    IsReducedAccessStructure gammaLemma41 ∧
    IsVectorSpaceAccessStructure gammaLemma41 ∧
    IsIdeal gammaLemma41 ∧
    optimalInfoRate gammaLemma41 = 1 ∧
    2 ∉ omegaSet 3 gammaLemma41 ∧
    ({0, 1} : Finset (Fin 4)) ∈ gammaLemma41 ∧
    wCount ({0, 1, 2} : Finset (Fin 4)) gammaLemma41 ≠ 3 ∧
    ({2, 3} : Finset (Fin 4)) ∈ gammaLemma41 := by
  let gens : Finset (Finset (Fin 4)) := {{0, 1}, {2, 3}}
  have hmin : gammaLemma41.minimalAuthorized = gens := by
    refine minimalAuthorized_eq_of_generators gammaLemma41 gens ?_ ?_ (by decide)
    · intro M hM; simp only [gens, mem_insert, mem_singleton] at hM
      rcases hM with rfl | rfl <;> rw [gammaLemma41_mem_iff] <;> simp
    · intro A hA; rcases (gammaLemma41_mem_iff A).mp hA with h01 | h23
      · exact ⟨{0, 1}, by simp [gens], h01⟩
      · exact ⟨{2, 3}, by simp [gens], h23⟩
  have hConn : ∀ p : Fin 4, gammaLemma41.IsEssential p := by
    intro p; rw [isEssential_iff_exists_minimalAuthorized, hmin]; fin_cases p <;> decide
  have hVS : IsVectorSpaceAccessStructure gammaLemma41 :=
    vectorSpaceAccessStructure_isVectorSpace (ZMod 2) fK2DisjointK2 fK2DisjointK2_ne_zero
  have hIdeal := IsVectorSpaceAccessStructure.isIdeal hVS
  refine ⟨?_, hConn,
    isReducedAccessStructure_of_minimalAuthorized gammaLemma41 gens hmin (by decide),
    hVS, hIdeal, hIdeal.optimalInfoRate_eq_one hConn, ?_,
    (gammaLemma41_mem_iff _).mpr (Or.inl Subset.rfl), ?_,
    (gammaLemma41_mem_iff _).mpr (Or.inr Subset.rfl)⟩
  · intro M hM; rw [hmin] at hM
    simp only [gens, mem_insert, mem_singleton] at hM
    rcases hM with rfl | rfl <;> decide
  · rw [mem_omegaSet_iff]; rintro ⟨Q, hQ3, hwQ⟩
    rw [wCount_def, hmin] at hwQ
    have hQp : Q ∈ (Finset.univ : Finset (Fin 4)).powerset := mem_powerset.mpr (subset_univ Q)
    have hall : ∀ R ∈ (Finset.univ : Finset (Fin 4)).powerset,
        R.card = 3 → (gens.filter (· ⊆ R)).card ≠ 2 := by decide
    exact hall Q hQp hQ3 hwQ
  · rw [wCount_def, hmin]; decide

/-- **Refutation of Lemma 4.1** (`main.tex` lines 311–326) at `k = 2`:
no general theorem of the form of Lemma 4.1 holds for `2 ≤ k`, even for connected, reduced,
ideal vector-space access structures. -/
theorem not_lemma_4_1 :
    ¬ (∀ (k : ℕ) (_hk : 2 ≤ k),
      ∀ (P : Type) [Fintype P] [DecidableEq P] [Nonempty P] (Γ : AccessStructure P),
        IsKHomogeneous k Γ →
        (∀ p : P, Γ.IsEssential p) →
        k ∉ omegaSet (k + 1) Γ →
        ((k : ℝ) - 1) / (k : ℝ) < optimalInfoRate Γ →
        ∀ (u : Fin (k + 1) → P) (v : P),
          Function.Injective u → (∀ r : Fin (k + 1), u r ≠ v) →
          (∀ (idx : Fin (k - 2) → {r : Fin (k + 1) // 2 ≤ r.val}),
            Function.Injective idx →
            ({u ⟨0, by omega⟩, u ⟨1, by omega⟩} ∪
              univ.image (fun t ↦ u (idx t).1)) ∈ Γ) →
          wCount (univ.image u) Γ = k + 1 ∨
            insert v ((univ.filter fun r : Fin (k + 1) ↦ 2 ≤ r.val).image u) ∉ Γ) := by
  intro h
  have hc := counterexample_lemma_4_1_k2
  let u : Fin 3 → Fin 4 := fun i ↦ ⟨i.val, by omega⟩
  have hu : Function.Injective u := fun i j hij ↦ by
    simpa [u, Fin.ext_iff] using hij
  have hv : ∀ r : Fin 3, u r ≠ (3 : Fin 4) := by
    intro r; fin_cases r <;> decide
  have himg : univ.image u = ({0, 1, 2} : Finset (Fin 4)) := by decide
  have h23 : insert (3 : Fin 4)
      ((univ.filter fun r : Fin 3 ↦ 2 ≤ r.val).image u) = ({2, 3} : Finset (Fin 4)) := by
    decide
  have hres := h 2 (by decide) (Fin 4) gammaLemma41 hc.1 hc.2.1 hc.2.2.2.2.2.2.1
    (by rw [hc.2.2.2.2.2.1]; norm_num) u 3 hu hv
    (fun idx _ ↦ by
      have hempty : (univ.image (fun t : Fin (2 - 2) ↦ u (idx t).1) : Finset (Fin 4)) = ∅ := by
        simp [Finset.univ_eq_empty]
      rw [hempty, union_empty]
      exact hc.2.2.2.2.2.2.2.1)
  rcases hres with hw | hnot
  · rw [himg] at hw
    exact hc.2.2.2.2.2.2.2.2.1 hw
  · rw [h23] at hnot
    exact hnot hc.2.2.2.2.2.2.2.2.2

end CounterexampleLemma41

section CounterexampleLemma43And44K2

/-- Vector-space assignment over `ZMod 3` in $\mathbb{F}_3^3$ realizing $K_3 \sqcup K_2$ on `Fin 5`:
minimal authorized subsets are `{0, 1}`, `{0, 2}`, `{1, 2}`, and `{3, 4}`. -/
@[expose] def fK3DisjointK2 : Option (Fin 5) → (Fin 3 → ZMod 3)
  | none => ![1, 0, 0]
  | some 0 => ![0, 1, 0]
  | some 1 => ![1, 1, 0]
  | some 2 => ![2, 1, 0]
  | some 3 => ![0, 0, 1]
  | some 4 => ![1, 0, 1]

lemma fK3DisjointK2_ne_zero : ∀ x : Option (Fin 5), fK3DisjointK2 x ≠ 0 := by
  intro x; rcases x with _ | p
  · decide
  · fin_cases p <;> decide

/-- The $2$-homogeneous vector-space access structure $K_3 \sqcup K_2$ on `Fin 5`. -/
@[expose] noncomputable def gammaLemma43K2 : AccessStructure (Fin 5) :=
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  vectorSpaceAccessStructure (ZMod 3) fK3DisjointK2

/-- **Counterexample to Lemma 4.3 at `k = 2`**:
On `Fin 5` over `ZMod 3`, `gammaLemma43K2` is $2$-homogeneous, connected, reduced, vector-space,
ideal ($\rho^* = 1 > 1/2$), satisfies $2 \notin \Omega(3, \Gamma)$, $w(\{0, 1, 2\}, \Gamma) = 3$,
and $\{3, 4\} \in \Gamma$, yet no pair $\{3, j\}$ or $\{4, j\}$ ($j \in \{0, 1, 2\}$) is
authorized. -/
theorem counterexample_lemma_4_3_k2 :
    IsKHomogeneous 2 gammaLemma43K2 ∧
    (∀ p : Fin 5, gammaLemma43K2.IsEssential p) ∧
    IsReducedAccessStructure gammaLemma43K2 ∧
    IsVectorSpaceAccessStructure gammaLemma43K2 ∧
    IsIdeal gammaLemma43K2 ∧
    optimalInfoRate gammaLemma43K2 = 1 ∧
    2 ∉ omegaSet 3 gammaLemma43K2 ∧
    wCount ({0, 1, 2} : Finset (Fin 5)) gammaLemma43K2 = 3 ∧
    ({3, 4} : Finset (Fin 5)) ∈ gammaLemma43K2 ∧
    ∀ j ∈ ({0, 1, 2} : Finset (Fin 5)),
      ({3, j} : Finset (Fin 5)) ∉ gammaLemma43K2 ∧
      ({4, j} : Finset (Fin 5)) ∉ gammaLemma43K2 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let gens : Finset (Finset (Fin 5)) := {{0, 1}, {0, 2}, {1, 2}, {3, 4}}
  have hqual : ∀ M ∈ gens, M ∈ gammaLemma43K2 := by
    intro M hM; simp only [gens, mem_insert, mem_singleton] at hM
    rcases hM with rfl | rfl | rfl | rfl
    · exact mem_vectorSpaceAccessStructure_of_coeffs ![2, 1, 0, 0, 0] (by decide)
    · exact mem_vectorSpaceAccessStructure_of_coeffs ![1, 0, 2, 0, 0] (by decide)
    · exact mem_vectorSpaceAccessStructure_of_coeffs ![0, 2, 1, 0, 0] (by decide)
    · exact mem_vectorSpaceAccessStructure_of_coeffs ![0, 0, 0, 2, 1] (by decide)
  have hmin : gammaLemma43K2.minimalAuthorized = gens := by
    refine minimalAuthorized_eq_of_generators gammaLemma43K2 gens hqual ?_ (by decide)
    intro A hA
    by_contra hnone; push Not at hnone
    have hAp : A ∈ (Finset.univ : Finset (Fin 5)).powerset := mem_powerset.mpr (subset_univ A)
    have hcov : A ⊆ {0, 3} ∨ A ⊆ {0, 4} ∨ A ⊆ {1, 3} ∨ A ⊆ {1, 4} ∨
        A ⊆ {2, 3} ∨ A ⊆ {2, 4} := by
      have hall : ∀ B ∈ (Finset.univ : Finset (Fin 5)).powerset, (∀ M ∈ gens, ¬ M ⊆ B) →
          B ⊆ {0, 3} ∨ B ⊆ {0, 4} ∨ B ⊆ {1, 3} ∨ B ⊆ {1, 4} ∨
          B ⊆ {2, 3} ∨ B ⊆ {2, 4} := by decide
      exact hall A hAp hnone
    rcases hcov with h | h | h | h | h | h
    · exact notMem_vectorSpaceAccessStructure_of_dual
        ![1, 0, 0] (by decide) (by intro p hp; fin_cases hp <;> decide)
        (gammaLemma43K2.mono h hA)
    · exact notMem_vectorSpaceAccessStructure_of_dual
        ![1, 0, 2] (by decide) (by intro p hp; fin_cases hp <;> decide)
        (gammaLemma43K2.mono h hA)
    · exact notMem_vectorSpaceAccessStructure_of_dual
        ![1, 2, 0] (by decide) (by intro p hp; fin_cases hp <;> decide)
        (gammaLemma43K2.mono h hA)
    · exact notMem_vectorSpaceAccessStructure_of_dual
        ![1, 2, 2] (by decide) (by intro p hp; fin_cases hp <;> decide)
        (gammaLemma43K2.mono h hA)
    · exact notMem_vectorSpaceAccessStructure_of_dual
        ![1, 1, 0] (by decide) (by intro p hp; fin_cases hp <;> decide)
        (gammaLemma43K2.mono h hA)
    · exact notMem_vectorSpaceAccessStructure_of_dual
        ![1, 1, 2] (by decide) (by intro p hp; fin_cases hp <;> decide)
        (gammaLemma43K2.mono h hA)
  have hConn : ∀ p : Fin 5, gammaLemma43K2.IsEssential p := by
    intro p; rw [isEssential_iff_exists_minimalAuthorized, hmin]; fin_cases p <;> decide
  have hVS : IsVectorSpaceAccessStructure gammaLemma43K2 :=
    vectorSpaceAccessStructure_isVectorSpace (ZMod 3) fK3DisjointK2 fK3DisjointK2_ne_zero
  have hIdeal := IsVectorSpaceAccessStructure.isIdeal hVS
  refine ⟨?_, hConn,
    isReducedAccessStructure_of_minimalAuthorized gammaLemma43K2 gens hmin (by decide),
    hVS, hIdeal, hIdeal.optimalInfoRate_eq_one hConn, ?_, ?_,
    hqual {3, 4} (by simp [gens]), ?_⟩
  · intro M hM; rw [hmin] at hM
    simp only [gens, mem_insert, mem_singleton] at hM
    rcases hM with rfl | rfl | rfl | rfl <;> decide
  · rw [mem_omegaSet_iff]; rintro ⟨Q, hQ3, hwQ⟩
    rw [wCount_def, hmin] at hwQ
    have hQp : Q ∈ (Finset.univ : Finset (Fin 5)).powerset := mem_powerset.mpr (subset_univ Q)
    have hall : ∀ R ∈ (Finset.univ : Finset (Fin 5)).powerset,
        R.card = 3 → (gens.filter (· ⊆ R)).card ≠ 2 := by decide
    exact hall Q hQp hQ3 hwQ
  · rw [wCount_def, hmin]; decide
  · intro j hj; fin_cases hj
    · exact ⟨notMem_vectorSpaceAccessStructure_of_dual
          ![1, 0, 0] (by decide) (by intro p hp; fin_cases hp <;> decide),
        notMem_vectorSpaceAccessStructure_of_dual
          ![1, 0, 2] (by decide) (by intro p hp; fin_cases hp <;> decide)⟩
    · exact ⟨notMem_vectorSpaceAccessStructure_of_dual
          ![1, 2, 0] (by decide) (by intro p hp; fin_cases hp <;> decide),
        notMem_vectorSpaceAccessStructure_of_dual
          ![1, 2, 2] (by decide) (by intro p hp; fin_cases hp <;> decide)⟩
    · exact ⟨notMem_vectorSpaceAccessStructure_of_dual
          ![1, 1, 0] (by decide) (by intro p hp; fin_cases hp <;> decide),
        notMem_vectorSpaceAccessStructure_of_dual
          ![1, 1, 2] (by decide) (by intro p hp; fin_cases hp <;> decide)⟩

/-- **Refutation of Lemma 4.3** (`main.tex` lines 408–424) at `k = 2`:
no general theorem of the form of Lemma 4.3 holds for `2 ≤ k`, even for connected, reduced,
ideal vector-space access structures. -/
theorem not_lemma_4_3 :
    ¬ (∀ (k : ℕ) (_hk : 2 ≤ k),
      ∀ (P : Type) [Fintype P] [DecidableEq P] [Nonempty P] (Γ : AccessStructure P),
        IsKHomogeneous k Γ →
        (∀ p : P, Γ.IsEssential p) →
        ((k : ℝ) - 1) / (k : ℝ) < optimalInfoRate Γ →
        ∀ (a : Fin (k + 1) → P) (b₁ b₂ : P),
          Function.Injective a → (∀ i : Fin (k + 1), a i ≠ b₁) →
          (∀ i : Fin (k + 1), a i ≠ b₂) → b₁ ≠ b₂ →
          wCount (univ.image a) Γ = k + 1 →
          (∀ (idx : Fin (k - 3) → {r : Fin (k + 1) // 1 ≤ r.val}),
            Function.Injective idx →
            ({a ⟨0, by omega⟩, b₁, b₂} ∪
              univ.image (fun t ↦ a (idx t).1)) ∈ Γ) →
          ∃ (idx : Fin (k - 1) → Fin (k + 1)),
            Function.Injective idx ∧
            (insert b₁ (univ.image (fun t ↦ a (idx t))) ∈ Γ ∨
              insert b₂ (univ.image (fun t ↦ a (idx t))) ∈ Γ)) := by
  intro h
  have hc := counterexample_lemma_4_3_k2
  let a : Fin 3 → Fin 5 := fun i ↦ ⟨i.val, by omega⟩
  have ha : Function.Injective a := fun i j hij ↦ by
    simpa [a, Fin.ext_iff] using hij
  have hb₁ : ∀ i : Fin 3, a i ≠ (3 : Fin 5) := by
    intro i; fin_cases i <;> decide
  have hb₂ : ∀ i : Fin 3, a i ≠ (4 : Fin 5) := by
    intro i; fin_cases i <;> decide
  have himg : univ.image a = ({0, 1, 2} : Finset (Fin 5)) := by decide
  have h034 : ({a ⟨0, by decide⟩, 3, 4} : Finset (Fin 5)) ∈ gammaLemma43K2 :=
    gammaLemma43K2.mono (by decide) hc.2.2.2.2.2.2.2.2.1
  obtain ⟨idx, _, hmem⟩ := h 2 (by decide) (Fin 5) gammaLemma43K2 hc.1 hc.2.1
    (by rw [hc.2.2.2.2.2.1]; norm_num) a 3 4 ha hb₁ hb₂ (by decide)
    (by rw [himg]; exact hc.2.2.2.2.2.2.2.1)
    (fun idx _ ↦ by
      have hempty : (univ.image (fun t : Fin (2 - 3) ↦ a (idx t).1) : Finset (Fin 5)) = ∅ := by
        simp [Finset.univ_eq_empty]
      rw [hempty, union_empty]
      exact h034)
  let j : Fin 3 := idx ⟨0, by decide⟩
  have himg1 : (univ.image (fun t : Fin (2 - 1) ↦ a (idx t)) : Finset (Fin 5)) = {a j} := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_singleton]
    refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hx ↦ ⟨⟨0, by decide⟩, hx.symm⟩⟩
    rw [Fin.eq_zero t] at ht
    exact ht.symm
  rw [himg1] at hmem
  have h_mem012 : a j ∈ ({0, 1, 2} : Finset (Fin 5)) := by
    rw [← himg]; exact mem_image_of_mem _ (mem_univ j)
  have hnot := hc.2.2.2.2.2.2.2.2.2 (a j) h_mem012
  rcases hmem with h1 | h2
  · exact hnot.1 h1
  · exact hnot.2 h2

/-- **Counterexample to Lemma 4.4 at `k = 2`**:
On `Fin 5` over `ZMod 3`, `gammaLemma43K2` ($K_3 \sqcup K_2$) is $2$-homogeneous, connected,
reduced, vector-space, ideal ($\rho^* = 1 > 1/2$), satisfies $2 \notin \Omega(3, \Gamma)$,
$w(\{0, 1, 2\}, \Gamma) = 3$, $\{0, 1, 3\} \in \Gamma$, and $\{1, 2, 3\} \in \Gamma$ (the
degenerate $k - 3 = 0$ instances of `(4.9)` and `(4.10)`), yet `{0, 3} ∉ Γ` and the induced
access structure `induce Γ {0, 1, 2, 3}` is not `(2, 4)`-threshold. -/
theorem counterexample_lemma_4_4_k2 :
    IsKHomogeneous 2 gammaLemma43K2 ∧
    (∀ p : Fin 5, gammaLemma43K2.IsEssential p) ∧
    IsReducedAccessStructure gammaLemma43K2 ∧
    IsVectorSpaceAccessStructure gammaLemma43K2 ∧
    IsIdeal gammaLemma43K2 ∧
    optimalInfoRate gammaLemma43K2 = 1 ∧
    ((2 : ℝ) - 1) / (2 : ℝ) < optimalInfoRate gammaLemma43K2 ∧
    2 ∉ omegaSet 3 gammaLemma43K2 ∧
    wCount ({0, 1, 2} : Finset (Fin 5)) gammaLemma43K2 = 3 ∧
    ({0, 1, 3} : Finset (Fin 5)) ∈ gammaLemma43K2 ∧
    ({1, 2, 3} : Finset (Fin 5)) ∈ gammaLemma43K2 ∧
    ({0, 3} : Finset (Fin 5)) ∉ gammaLemma43K2 ∧
    induce gammaLemma43K2 ({0, 1, 2, 3} : Finset (Fin 5)) ≠
      AccessStructure.threshold _ 2 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h43 := counterexample_lemma_4_3_k2
  have h01 : ({0, 1} : Finset (Fin 5)) ∈ gammaLemma43K2 :=
    mem_vectorSpaceAccessStructure_of_coeffs ![2, 1, 0, 0, 0] (by decide)
  have h12 : ({1, 2} : Finset (Fin 5)) ∈ gammaLemma43K2 :=
    mem_vectorSpaceAccessStructure_of_coeffs ![0, 2, 1, 0, 0] (by decide)
  have h013 : ({0, 1, 3} : Finset (Fin 5)) ∈ gammaLemma43K2 :=
    gammaLemma43K2.mono (by decide) h01
  have h123 : ({1, 2, 3} : Finset (Fin 5)) ∈ gammaLemma43K2 :=
    gammaLemma43K2.mono (by decide) h12
  have h03 : ({0, 3} : Finset (Fin 5)) ∉ gammaLemma43K2 := by
    have h30 := (h43.2.2.2.2.2.2.2.2.2 0 (by decide)).1
    rwa [Finset.pair_comm] at h30
  have hnotT :
      induce gammaLemma43K2 ({0, 1, 2, 3} : Finset (Fin 5)) ≠
        AccessStructure.threshold _ 2 := by
    intro hT
    let E : Finset ↥({0, 1, 2, 3} : Finset (Fin 5)) := {⟨0, by decide⟩, ⟨3, by decide⟩}
    have hE2 : 2 ≤ E.card := by decide
    have hEq := ((eq_threshold_iff _ 2).mp hT E).mpr hE2
    rw [mem_induce] at hEq
    have himg : E.image Subtype.val = ({0, 3} : Finset (Fin 5)) := by
      ext x; simp [E]
    exact h03 (himg ▸ hEq)
  refine ⟨h43.1, h43.2.1, h43.2.2.1, h43.2.2.2.1, h43.2.2.2.2.1, h43.2.2.2.2.2.1,
    by rw [h43.2.2.2.2.2.1]; norm_num, h43.2.2.2.2.2.2.1, h43.2.2.2.2.2.2.2.1,
    h013, h123, h03, hnotT⟩

/-- **Refutation of the unrestricted Lemma 4.4** (`main.tex` lines 465–598) at
`k = 2`: no general theorem of the form of Lemma 4.4 holds for `2 ≤ k`, even for connected,
reduced, ideal vector-space access structures. -/
theorem not_lemma_4_4 :
    ¬ (∀ (k : ℕ) (_hk : 2 ≤ k),
      ∀ (P : Type) [Fintype P] [DecidableEq P] [Nonempty P] (Γ : AccessStructure P),
        IsKHomogeneous k Γ →
        (∀ p : P, Γ.IsEssential p) →
        k ∉ omegaSet (k + 1) Γ →
        ((k : ℝ) - 1) / (k : ℝ) < optimalInfoRate Γ →
        ∀ (a : Fin (k + 1) → P) (b : P),
          Function.Injective a → (∀ i : Fin (k + 1), a i ≠ b) →
          wCount (univ.image a) Γ = k + 1 →
          (∀ (idx : Fin (k - 3) → {j : Fin (k + 1) // 2 ≤ j.val}),
            Function.Injective idx →
            ({a ⟨0, by omega⟩, a ⟨1, by omega⟩, b} ∪
              univ.image (fun t ↦ a (idx t).1)) ∈ Γ) →
          (∀ (idx : Fin (k - 3) → {j : Fin (k + 1) // j.val < k - 1}),
            Function.Injective idx →
            ({a ⟨k - 1, by omega⟩, a ⟨k, by omega⟩, b} ∪
              univ.image (fun t ↦ a (idx t).1)) ∈ Γ) →
          induce Γ (insert b (univ.image a)) = AccessStructure.threshold _ k) := by
  intro h
  have hc := counterexample_lemma_4_4_k2
  let a : Fin 3 → Fin 5 := fun i ↦ ⟨i.val, by omega⟩
  have ha : Function.Injective a := fun i j hij ↦ by
    simpa [a, Fin.ext_iff] using hij
  have hb : ∀ i : Fin 3, a i ≠ (3 : Fin 5) := by
    intro i
    fin_cases i <;> decide
  have himg : univ.image a = ({0, 1, 2} : Finset (Fin 5)) := by
    ext x
    fin_cases x <;> decide
  have hins : insert (3 : Fin 5) (univ.image a) = ({0, 1, 2, 3} : Finset (Fin 5)) := by
    rw [himg]
    decide
  have hT := h 2 (by decide) (Fin 5) gammaLemma43K2
    hc.1 hc.2.1 hc.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 a 3 ha hb
    (by rw [himg]; exact hc.2.2.2.2.2.2.2.2.1)
    (fun idx _ ↦ by
      have hempty : (univ.image (fun t : Fin (2 - 3) ↦ a (idx t).1) : Finset (Fin 5)) = ∅ := by
        simp [Finset.univ_eq_empty]
      rw [hempty, union_empty]
      exact hc.2.2.2.2.2.2.2.2.2.1)
    (fun idx _ ↦ by
      have hempty : (univ.image (fun t : Fin (2 - 3) ↦ a (idx t).1) : Finset (Fin 5)) = ∅ := by
        simp [Finset.univ_eq_empty]
      rw [hempty, union_empty]
      exact hc.2.2.2.2.2.2.2.2.2.2.1)
  rw [hins] at hT
  exact hc.2.2.2.2.2.2.2.2.2.2.2.2 hT

end CounterexampleLemma43And44K2

end Papers.arxiv_2309_07479
