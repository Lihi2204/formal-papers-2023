module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédérique Bassino, Cyril Nicaud, Pascal
   Weil, "Random Generation of Subgroups of the Modular Group with a Fixed Isomorphism Type",
   arXiv:2310.18923, https://arxiv.org/abs/2310.18923v2, DOI: https://doi.org/10.37236/12559.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18923.LabeledGraph

/-!
# Moves on Labeled `PSL(2, ℤ)`-Cyclically Reduced Graphs

Formalization of the forward moves in Section 3.1 of Bassino, Nicaud, and Weil, *Random Generation
of Subgroups of the Modular Group with a Fixed Isomorphism Type* (`arXiv:2310.18923`):
combinatorial type updates, shift graphs, the $\lambda_3$-, $\lambda_{2,1}$-, $\lambda_{2,2}$-,
$\kappa_3$-, and exceptional moves on weakly labeled `PSL(2, ℤ)`-cyclically reduced graphs,
together with their existence/partition lemmas. The inverse constructions and bijection lemmas
(Lemmas 3.1, 3.2, and 3.3) live in `MovesBijection.lean`.
-/

namespace Papers.arxiv_2310_18923

public section

open Finset WeakLabeledGraph

/-! ### Combinatorial Type Arithmetic for Moves -/

/-- Combinatorial type update $\tau + \lambda_3 = (n-1, k_2-1, k_3, \ell_2+1, \ell_3-1)$. -/
def tauAddLambda3 (τ : CombType) : CombType := ⟨τ.n - 1, τ.k₂ - 1, τ.k₃, τ.l₂ + 1, τ.l₃ - 1⟩
/-- Combinatorial type update $\tau + \lambda_{2,1} = (n-1, k_2, k_3+1, \ell_2-1, \ell_3)$. -/
def tauAddLambda21 (τ : CombType) : CombType := ⟨τ.n - 1, τ.k₂, τ.k₃ + 1, τ.l₂ - 1, τ.l₃⟩
/-- Combinatorial type update $\tau + \lambda_{2,2} = (n-2, k_2-1, k_3-1, \ell_2, \ell_3)$. -/
def tauAddLambda22 (τ : CombType) : CombType := ⟨τ.n - 2, τ.k₂ - 1, τ.k₃ - 1, τ.l₂, τ.l₃⟩
/-- Combinatorial type update $\tau + \kappa_3 = (n-2, k_2-1, k_3-1, \ell_2, \ell_3)$. -/
def tauAddKappa3 (τ : CombType) : CombType := ⟨τ.n - 2, τ.k₂ - 1, τ.k₃ - 1, τ.l₂, τ.l₃⟩

theorem tauAddLambda3_def (τ : CombType) :
    tauAddLambda3 τ = ⟨τ.n - 1, τ.k₂ - 1, τ.k₃, τ.l₂ + 1, τ.l₃ - 1⟩ := by rfl
theorem tauAddLambda21_def (τ : CombType) :
    tauAddLambda21 τ = ⟨τ.n - 1, τ.k₂, τ.k₃ + 1, τ.l₂ - 1, τ.l₃⟩ := by rfl
theorem tauAddLambda22_def (τ : CombType) :
    tauAddLambda22 τ = ⟨τ.n - 2, τ.k₂ - 1, τ.k₃ - 1, τ.l₂, τ.l₃⟩ := by rfl
theorem tauAddKappa3_def (τ : CombType) :
    tauAddKappa3 τ = ⟨τ.n - 2, τ.k₂ - 1, τ.k₃ - 1, τ.l₂, τ.l₃⟩ := by rfl

@[simp] theorem tauAddLambda3_n (τ : CombType) : (tauAddLambda3 τ).n = τ.n - 1 := by rfl
@[simp] theorem tauAddLambda3_k₂ (τ : CombType) : (tauAddLambda3 τ).k₂ = τ.k₂ - 1 := by rfl
@[simp] theorem tauAddLambda3_k₃ (τ : CombType) : (tauAddLambda3 τ).k₃ = τ.k₃ := by rfl
@[simp] theorem tauAddLambda3_l₂ (τ : CombType) : (tauAddLambda3 τ).l₂ = τ.l₂ + 1 := by rfl
@[simp] theorem tauAddLambda3_l₃ (τ : CombType) : (tauAddLambda3 τ).l₃ = τ.l₃ - 1 := by rfl

@[simp] theorem tauAddLambda21_n (τ : CombType) : (tauAddLambda21 τ).n = τ.n - 1 := by rfl
@[simp] theorem tauAddLambda21_k₂ (τ : CombType) : (tauAddLambda21 τ).k₂ = τ.k₂ := by rfl
@[simp] theorem tauAddLambda21_k₃ (τ : CombType) : (tauAddLambda21 τ).k₃ = τ.k₃ + 1 := by rfl
@[simp] theorem tauAddLambda21_l₂ (τ : CombType) : (tauAddLambda21 τ).l₂ = τ.l₂ - 1 := by rfl
@[simp] theorem tauAddLambda21_l₃ (τ : CombType) : (tauAddLambda21 τ).l₃ = τ.l₃ := by rfl

@[simp] theorem tauAddLambda22_n (τ : CombType) : (tauAddLambda22 τ).n = τ.n - 2 := by rfl
@[simp] theorem tauAddLambda22_k₂ (τ : CombType) : (tauAddLambda22 τ).k₂ = τ.k₂ - 1 := by rfl
@[simp] theorem tauAddLambda22_k₃ (τ : CombType) : (tauAddLambda22 τ).k₃ = τ.k₃ - 1 := by rfl
@[simp] theorem tauAddLambda22_l₂ (τ : CombType) : (tauAddLambda22 τ).l₂ = τ.l₂ := by rfl
@[simp] theorem tauAddLambda22_l₃ (τ : CombType) : (tauAddLambda22 τ).l₃ = τ.l₃ := by rfl

@[simp] theorem tauAddKappa3_n (τ : CombType) : (tauAddKappa3 τ).n = τ.n - 2 := by rfl
@[simp] theorem tauAddKappa3_k₂ (τ : CombType) : (tauAddKappa3 τ).k₂ = τ.k₂ - 1 := by rfl
@[simp] theorem tauAddKappa3_k₃ (τ : CombType) : (tauAddKappa3 τ).k₃ = τ.k₃ - 1 := by rfl
@[simp] theorem tauAddKappa3_l₂ (τ : CombType) : (tauAddKappa3 τ).l₂ = τ.l₂ := by rfl
@[simp] theorem tauAddKappa3_l₃ (τ : CombType) : (tauAddKappa3 τ).l₃ = τ.l₃ := by rfl

/-! ### Normalization, Shift Graphs, and Shared Helpers -/

/-- Shift all vertex labels of `Δ` by `shift1 v`, leaving label `v` unused. -/
noncomputable def shiftGraph1 (Δ : WeakLabeledGraph) (v : ℕ) : WeakLabeledGraph :=
  Δ.relabel (shift1 v) (fun u hu ↦ shift1_pos (Δ.verts_pos u hu))
    ((shift1_strictMono v).strictMonoOn _).injOn

/-- Shift all vertex labels of `Δ` by `shift2 v w`, leaving distinct labels `v, w` unused. -/
noncomputable def shiftGraph2 (Δ : WeakLabeledGraph) {v w : ℕ} (hvw : v ≠ w) : WeakLabeledGraph :=
  Δ.relabel (shift2 v w) (fun u hu ↦ shift2_pos (Δ.verts_pos u hu))
    ((shift2_strictMono hvw).strictMonoOn _).injOn

@[simp] theorem shiftGraph1_verts (Δ : WeakLabeledGraph) (v : ℕ) :
    (shiftGraph1 Δ v).verts = Δ.verts.image (shift1 v) := relabel_verts _ _ _ _
@[simp] theorem shiftGraph2_verts (Δ : WeakLabeledGraph) {v w : ℕ} (hvw : v ≠ w) :
    (shiftGraph2 Δ hvw).verts = Δ.verts.image (shift2 v w) := relabel_verts _ _ _ _

@[simp] theorem shiftGraph1_combType (Δ : WeakLabeledGraph) (v : ℕ) :
    (shiftGraph1 Δ v).combType = Δ.combType := relabel_combType _ _ _ _
@[simp] theorem shiftGraph2_combType (Δ : WeakLabeledGraph) {v w : ℕ} (hvw : v ≠ w) :
    (shiftGraph2 Δ hvw).combType = Δ.combType := relabel_combType _ _ _ _

theorem not_mem_shiftGraph1_verts (Δ : WeakLabeledGraph) (v : ℕ) :
    v ∉ (shiftGraph1 Δ v).verts := by
  rw [shiftGraph1_verts, mem_image]; rintro ⟨u, _, hu⟩; exact shift1_ne v u hu
theorem not_mem_shiftGraph2_verts_left (Δ : WeakLabeledGraph) {v w : ℕ} (hvw : v ≠ w) :
    v ∉ (shiftGraph2 Δ hvw).verts := by
  rw [shiftGraph2_verts, mem_image]; rintro ⟨u, _, hu⟩; exact shift2_ne_left hvw u hu
theorem not_mem_shiftGraph2_verts_right (Δ : WeakLabeledGraph) {v w : ℕ} (hvw : v ≠ w) :
    w ∉ (shiftGraph2 Δ hvw).verts := by
  rw [shiftGraph2_verts, mem_image]; rintro ⟨u, _, hu⟩; exact shift2_ne_right hvw u hu

theorem shiftGraph1_aEdge (Δ : WeakLabeledGraph) (v : ℕ) {u : ℕ} (hu : u ∈ Δ.verts) :
    (shiftGraph1 Δ v).aEdge (shift1 v u) = (Δ.aEdge u).map (shift1 v) :=
  relabel_aEdge Δ (shift1 v) _ _ hu
theorem shiftGraph1_bEdge (Δ : WeakLabeledGraph) (v : ℕ) {u : ℕ} (hu : u ∈ Δ.verts) :
    (shiftGraph1 Δ v).bEdge (shift1 v u) = (Δ.bEdge u).map (shift1 v) :=
  relabel_bEdge Δ (shift1 v) _ _ hu
theorem shiftGraph2_aEdge (Δ : WeakLabeledGraph) {v w : ℕ} (hvw : v ≠ w) {u : ℕ}
    (hu : u ∈ Δ.verts) :
    (shiftGraph2 Δ hvw).aEdge (shift2 v w u) = (Δ.aEdge u).map (shift2 v w) :=
  relabel_aEdge Δ (shift2 v w) _ _ hu
theorem shiftGraph2_bEdge (Δ : WeakLabeledGraph) {v w : ℕ} (hvw : v ≠ w) {u : ℕ}
    (hu : u ∈ Δ.verts) :
    (shiftGraph2 Δ hvw).bEdge (shift2 v w u) = (Δ.bEdge u).map (shift2 v w) :=
  relabel_bEdge Δ (shift2 v w) _ _ hu

theorem normMap_Icc {m x : ℕ} (hx : x ∈ Icc 1 m) : normMap (Icc 1 m) x = x := by
  rw [normMap_def]; rw [mem_Icc] at hx
  have hf : (Icc 1 m).filter (· < x) = Icc 1 (x - 1) := by
    ext y; simp only [mem_filter, mem_Icc]; omega
  rw [hf, Nat.card_Icc]; omega

theorem normMap_erase_shift1 {n v x : ℕ} (hv1 : 1 ≤ v) (hvn : v ≤ n) (hx : x ∈ Icc 1 (n - 1)) :
    normMap ((Icc 1 n).erase v) (shift1 v x) = x := by
  rw [← image_shift1_Icc hv1 hvn,
    normMap_image_of_strictMonoOn ((shift1_strictMono v).strictMonoOn _) hx, normMap_Icc hx]

theorem shift1_normMap_erase {n v y : ℕ} (hv1 : 1 ≤ v) (hvn : v ≤ n)
    (hy : y ∈ (Icc 1 n).erase v) :
    shift1 v (normMap ((Icc 1 n).erase v) y) = y := by
  rw [← image_shift1_Icc hv1 hvn] at hy
  rcases mem_image.mp hy with ⟨x, hx, rfl⟩; rw [normMap_erase_shift1 hv1 hvn hx]

theorem normMap_erase2_shift2 {n v w x : ℕ} (hvw : v ≠ w) (hv1 : 1 ≤ v) (hvn : v ≤ n)
    (hw1 : 1 ≤ w) (hwn : w ≤ n) (hx : x ∈ Icc 1 (n - 2)) :
    normMap (((Icc 1 n).erase v).erase w) (shift2 v w x) = x := by
  rw [← image_shift2_Icc hvw hv1 hvn hw1 hwn,
    normMap_image_of_strictMonoOn ((shift2_strictMono hvw).strictMonoOn _) hx, normMap_Icc hx]

theorem shift2_normMap_erase2 {n v w y : ℕ} (hvw : v ≠ w) (hv1 : 1 ≤ v) (hvn : v ≤ n)
    (hw1 : 1 ≤ w) (hwn : w ≤ n) (hy : y ∈ ((Icc 1 n).erase v).erase w) :
    shift2 v w (normMap (((Icc 1 n).erase v).erase w) y) = y := by
  rw [← image_shift2_Icc hvw hv1 hvn hw1 hwn] at hy
  rcases mem_image.mp hy with ⟨x, hx, rfl⟩
  rw [normMap_erase2_shift2 hvw hv1 hvn hw1 hwn hx]

private lemma relabel_relabel_id (Γ : WeakLabeledGraph) (f g : ℕ → ℕ)
    (hf_pos : ∀ v ∈ Γ.verts, 1 ≤ f v) (hf_inj : Set.InjOn f Γ.verts)
    (hg_pos : ∀ y ∈ (Γ.relabel f hf_pos hf_inj).verts, 1 ≤ g y)
    (hg_inj : Set.InjOn g (Γ.relabel f hf_pos hf_inj).verts)
    (hfg : ∀ v ∈ Γ.verts, g (f v) = v) :
    (Γ.relabel f hf_pos hf_inj).relabel g hg_pos hg_inj = Γ := by
  have hv : ((Γ.relabel f hf_pos hf_inj).relabel g hg_pos hg_inj).verts = Γ.verts := by
    rw [relabel_verts, relabel_verts]; ext x; simp only [mem_image]
    exact ⟨by rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; rwa [hfg v hv],
      fun hx ↦ ⟨f x, ⟨x, hx, rfl⟩, hfg x hx⟩⟩
  apply ext_on_verts hv
  · intro u hu; rw [hv] at hu
    have h1 := relabel_aEdge (Γ.relabel f hf_pos hf_inj) g hg_pos hg_inj
      (by rw [relabel_verts]; exact mem_image_of_mem f hu)
    rw [hfg u hu, relabel_aEdge Γ f hf_pos hf_inj hu] at h1; rw [h1]
    cases ha : Γ.aEdge u with | none => rfl | some z => simp [hfg z (Γ.aEdge_mem ha).2]
  · intro u hu; rw [hv] at hu
    have h1 := relabel_bEdge (Γ.relabel f hf_pos hf_inj) g hg_pos hg_inj
      (by rw [relabel_verts]; exact mem_image_of_mem f hu)
    rw [hfg u hu, relabel_bEdge Γ f hf_pos hf_inj hu] at h1; rw [h1]
    cases hb : Γ.bEdge u with | none => rfl | some z => simp [hfg z (Γ.bEdge_mem hb).2]

theorem norm_shiftGraph1 {Γ : WeakLabeledGraph} (hΓ : Γ.IsProperlyLabeled) (v : ℕ) :
    (shiftGraph1 Γ v).norm = Γ := by
  unfold shiftGraph1
  rw [norm_relabel_of_strictMonoOn Γ _ ((shift1_strictMono v).strictMonoOn _),
    norm_eq_self_of_isProperlyLabeled hΓ]

theorem norm_shiftGraph2 {Γ : WeakLabeledGraph} (hΓ : Γ.IsProperlyLabeled) {v w : ℕ}
    (hvw : v ≠ w) : (shiftGraph2 Γ hvw).norm = Γ := by
  unfold shiftGraph2
  rw [norm_relabel_of_strictMonoOn Γ _ ((shift2_strictMono hvw).strictMonoOn _),
    norm_eq_self_of_isProperlyLabeled hΓ]

theorem shiftGraph1_norm {Γ : WeakLabeledGraph} {n v : ℕ} (hΓ : Γ.verts = (Icc 1 n).erase v)
    (hv1 : 1 ≤ v) (hvn : v ≤ n) : shiftGraph1 Γ.norm v = Γ := by
  unfold shiftGraph1; rw [norm_def]
  exact relabel_relabel_id _ _ _ _ _ _ _ fun u hu ↦ by
    rw [hΓ]; exact shift1_normMap_erase hv1 hvn (hΓ ▸ hu)

theorem shiftGraph2_norm {Γ : WeakLabeledGraph} {n v w : ℕ}
    (hΓ : Γ.verts = ((Icc 1 n).erase v).erase w) (hvw : v ≠ w) (hv1 : 1 ≤ v) (hvn : v ≤ n)
    (hw1 : 1 ≤ w) (hwn : w ≤ n) : shiftGraph2 Γ.norm hvw = Γ := by
  unfold shiftGraph2; rw [norm_def]
  exact relabel_relabel_id _ _ _ _ _ _ _ fun u hu ↦ by
    rw [hΓ]; exact shift2_normMap_erase2 hvw hv1 hvn hw1 hwn (hΓ ▸ hu)

theorem insert_shiftGraph1_verts {Δ : WeakLabeledGraph} {n v : ℕ}
    (hΔ : Δ.verts = Icc 1 (n - 1)) (hv1 : 1 ≤ v) (hvn : v ≤ n) :
    insert v (shiftGraph1 Δ v).verts = Icc 1 n := by
  rw [shiftGraph1_verts, hΔ, image_shift1_Icc hv1 hvn, insert_erase (mem_Icc.mpr ⟨hv1, hvn⟩)]

theorem insert_shiftGraph2_verts {Δ : WeakLabeledGraph} {n v w : ℕ}
    (hΔ : Δ.verts = Icc 1 (n - 2)) (hvw : v ≠ w) (hv1 : 1 ≤ v) (hvn : v ≤ n) (hw1 : 1 ≤ w)
    (hwn : w ≤ n) : insert v (insert w (shiftGraph2 Δ hvw).verts) = Icc 1 n := by
  rw [shiftGraph2_verts, hΔ, image_shift2_Icc hvw hv1 hvn hw1 hwn,
    insert_erase (mem_erase.mpr ⟨hvw.symm, mem_Icc.mpr ⟨hw1, hwn⟩⟩),
    insert_erase (mem_Icc.mpr ⟨hv1, hvn⟩)]

private lemma natAdj_symm {a b : ℕ → Option ℕ} (ha : ∀ {u v}, a u = some v → a v = some u)
    {u v : ℕ} (h : NatAdj a b u v) : NatAdj a b v u := by
  rw [natAdj_iff] at h ⊢; rcases h with h | h | h
  exacts [Or.inl (ha h), Or.inr (Or.inr h), Or.inr (Or.inl h)]

private lemma rtg_a {a b : ℕ → Option ℕ} {u v : ℕ} (h : a u = some v) :
    Relation.ReflTransGen (NatAdj a b) u v :=
  Relation.ReflTransGen.single ((natAdj_iff a b u v).mpr (Or.inl h))

private lemma rtg_b {a b : ℕ → Option ℕ} {u v : ℕ} (h : b u = some v) :
    Relation.ReflTransGen (NatAdj a b) u v :=
  Relation.ReflTransGen.single ((natAdj_iff a b u v).mpr (Or.inr (Or.inl h)))

private lemma rtg_bi {a b : ℕ → Option ℕ} {u v : ℕ} (h : b v = some u) :
    Relation.ReflTransGen (NatAdj a b) u v :=
  Relation.ReflTransGen.single ((natAdj_iff a b u v).mpr (Or.inr (Or.inr h)))

private lemma conn_bypass {a b a' b' : ℕ → Option ℕ} {V V' : Finset ℕ}
    (ha_symm : ∀ {u v}, a u = some v → a v = some u)
    (hconn : ∀ u ∈ V, ∀ v ∈ V, Relation.ReflTransGen (NatAdj a b) u v) (hsub : V' ⊆ V)
    (hstep : ∀ {x y}, x ∈ V' → y ∈ V' → NatAdj a b x y →
      Relation.ReflTransGen (NatAdj a' b') x y)
    (hbr : ∀ {x y}, x ∈ V' → y ∈ V' → (∃ z ∉ V', NatAdj a b x z) →
      (∃ z ∉ V', NatAdj a b y z) → Relation.ReflTransGen (NatAdj a' b') x y) :
    ∀ u ∈ V', ∀ v ∈ V', Relation.ReflTransGen (NatAdj a' b') u v := by
  intro u hu v hv
  suffices h : ∀ w, Relation.ReflTransGen (NatAdj a b) u w →
      (w ∈ V' → Relation.ReflTransGen (NatAdj a' b') u w) ∧
      (w ∉ V' → ∃ x ∈ V', Relation.ReflTransGen (NatAdj a' b') u x ∧
        ∃ z ∉ V', NatAdj a b x z) from (h v (hconn u (hsub hu) v (hsub hv))).1 hv
  intro w hpw; induction hpw with
  | refl => exact ⟨fun _ ↦ .refl, fun hnu ↦ absurd hu hnu⟩
  | @tail c d _ hcd ih =>
    by_cases hc : c ∈ V'
    · exact ⟨fun hd ↦ (ih.1 hc).trans (hstep hc hd hcd),
        fun hnd ↦ ⟨c, hc, ih.1 hc, d, hnd, hcd⟩⟩
    · rcases ih.2 hc with ⟨x, hx, hux, z, hnz, hxz⟩
      exact ⟨fun hd ↦ hux.trans (hbr hx hd ⟨z, hnz, hxz⟩ ⟨c, hc, natAdj_symm ha_symm hcd⟩),
        fun _ ↦ ⟨x, hx, hux, z, hnz, hxz⟩⟩

private lemma exists_adj_out (Γ : WeakLabeledGraph) {S : Finset ℕ} {x₀ y₀ : ℕ}
    (hx₀ : x₀ ∈ S) (hx₀V : x₀ ∈ Γ.verts) (hy₀V : y₀ ∈ Γ.verts) (hy₀ : y₀ ∉ S) :
    ∃ x ∈ S, ∃ y ∈ Γ.verts, y ∉ S ∧ NatAdj Γ.aEdge Γ.bEdge x y := by
  suffices h : ∀ w, Relation.ReflTransGen (NatAdj Γ.aEdge Γ.bEdge) x₀ w →
      w ∉ S → ∃ x ∈ S, ∃ y ∈ Γ.verts, y ∉ S ∧ NatAdj Γ.aEdge Γ.bEdge x y from
    h y₀ (Γ.connected x₀ hx₀V y₀ hy₀V) hy₀
  intro w hpw; induction hpw with
  | refl => intro h; exact absurd hx₀ h
  | @tail c d _ hcd ih =>
    intro hd; by_cases hc : c ∈ S
    · have hdV : d ∈ Γ.verts := by
        rw [natAdj_iff] at hcd; rcases hcd with h | h | h
        exacts [(Γ.aEdge_mem h).2, (Γ.bEdge_mem h).2, (Γ.bEdge_mem h).1]
      exact ⟨c, hc, d, hdV, hd, hcd⟩
    · exact ih hc

private lemma isoB_no_in (Γ : WeakLabeledGraph) {u v : ℕ} (huv : Γ.bEdge u = some v)
    (hv : Γ.bEdge v = none) (x : ℕ) : Γ.bEdge x ≠ some u := fun hx ↦ by
  have := Γ.bEdge_tri hx huv; rw [hv] at this; simp at this

private lemma fcard_eq {S T : Finset ℕ} {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ u, (u ∈ S ∧ p u) ↔ (u ∈ T ∧ q u)) : (S.filter p).card = (T.filter q).card :=
  congrArg card (by ext u; simp only [mem_filter]; exact h u)

private lemma fcard_erase {S T : Finset ℕ} {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    {v : ℕ} (hv : v ∈ T ∧ q v) (h : ∀ u, (u ∈ S ∧ p u) ↔ (u ≠ v ∧ u ∈ T ∧ q u)) :
    (S.filter p).card = (T.filter q).card - 1 := by
  have heq : S.filter p = (T.filter q).erase v := by
    ext u; simp only [mem_filter, mem_erase]; exact h u
  rw [heq, card_erase_of_mem (mem_filter.mpr hv)]

private lemma fcard_ins {S T : Finset ℕ} {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    {w : ℕ} (hw : w ∈ T → ¬ q w) (h : ∀ u, (u ∈ S ∧ p u) ↔ (u = w ∨ (u ∈ T ∧ q u))) :
    (S.filter p).card = (T.filter q).card + 1 := by
  have heq : S.filter p = insert w (T.filter q) := by
    ext u; simp only [mem_filter, mem_insert]; exact h u
  rw [heq, card_insert_of_notMem (by simp only [mem_filter, not_and]; exact hw)]

private lemma aEdge_ne {Γ : WeakLabeledGraph} {u z x y : ℕ}
    (hxy : Γ.aEdge x = some y) (huz : Γ.aEdge u = some z) (huy : u ≠ y) : z ≠ x :=
  fun h ↦ huy (Option.some.inj (hxy.symm.trans (Γ.aEdge_symm (h ▸ huz)))).symm

private lemma eq_ne1 {V : Finset ℕ} {v z : ℕ} (hz : z ∉ V.erase v) (hV : z ∈ V) : z = v := by
  by_contra h; exact hz (mem_erase.mpr ⟨h, hV⟩)

private lemma eq_ne2 {V : Finset ℕ} {v w z : ℕ} (hz : z ∉ (V.erase v).erase w) (hV : z ∈ V) :
    z = v ∨ z = w := by
  by_contra h; push Not at h; exact hz (mem_erase.mpr ⟨h.2, mem_erase.mpr ⟨h.1, hV⟩⟩)

private lemma card2 {V : Finset ℕ} {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b) :
    2 ≤ V.card := by
  have h := card_le_card (show ({a, b} : Finset ℕ) ⊆ V from fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
  rwa [card_pair hab] at h

private lemma card3 {V : Finset ℕ} {a b c : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : 3 ≤ V.card := by
  have h := card_le_card (show ({a, b, c} : Finset ℕ) ⊆ V from fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)
  rw [card_insert_of_notMem (by simp [hab, hca.symm]), card_pair hbc] at h; exact h

private lemma card4 {V : Finset ℕ} {a b c d : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hd : d ∈ V) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : 4 ≤ V.card := by
  have h := card_le_card (show ({a, b, c, d} : Finset ℕ) ⊆ V from fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  rw [card_insert_of_notMem (by simp [hab, hac, had]),
    card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd] at h; exact h

private lemma bErase2_ok {Γ : WeakLabeledGraph} {v w : ℕ}
    (hbI : ∀ {x y}, Γ.bEdge x = some y → x ≠ v ∧ x ≠ w → y ≠ v ∧ y ≠ w)
    (hbO : ∀ {x y}, Γ.bEdge x = some y → x = v ∨ x = w → y = v ∨ y = w) :
    let V' := (Γ.verts.erase v).erase w
    let b' : ℕ → Option ℕ := fun u ↦ if u = v ∨ u = w then none else Γ.bEdge u
    (∀ {u z}, b' u = some z → u ∈ V' ∧ z ∈ V') ∧
    (∀ {u₁ u₂ z}, b' u₁ = some z → b' u₂ = some z → u₁ = u₂) ∧
    (∀ {x y z}, b' x = some y → b' y = some z → b' z = some x) ∧
    (∀ u ∈ V', (b' u).isSome ∨ ∃ x ∈ V', b' x = some u) := by
  refine ⟨fun {u z} hu ↦ ?_, fun h₁ h₂ ↦ ?_, fun {_ _ z} h₁ h₂ ↦ ?_, fun u hu ↦ ?_⟩
  · dsimp only at hu; split_ifs at hu with huvw; push Not at huvw; have hz := hbI hu huvw
    exact ⟨mem_erase.mpr ⟨huvw.2, mem_erase.mpr ⟨huvw.1, (Γ.bEdge_mem hu).1⟩⟩,
      mem_erase.mpr ⟨hz.2, mem_erase.mpr ⟨hz.1, (Γ.bEdge_mem hu).2⟩⟩⟩
  · dsimp only at h₁ h₂; split_ifs at h₁ h₂; exact Γ.bEdge_inj h₁ h₂
  · dsimp only at h₁ h₂ ⊢; split_ifs at h₁ h₂ with hxv hyv; push Not at hxv hyv
    have htri := Γ.bEdge_tri h₁ h₂
    have hzv : ¬ (z = v ∨ z = w) := fun hz ↦ by
      rcases hbO htri hz with rfl | rfl <;> simp_all
    simp [hzv, htri]
  · have huw := (mem_erase.mp hu).1; have huv := (mem_erase.mp (mem_erase.mp hu).2).1
    rcases Γ.hasB u (mem_of_mem_erase (mem_of_mem_erase hu)) with hb | ⟨x, hx, hbx⟩
    · exact Or.inl (by simp [huv, huw, hb])
    · have hxw : ¬ (x = v ∨ x = w) := fun h ↦ by
        rcases hbO hbx h with rfl | rfl <;> simp_all
      push Not at hxw
      exact Or.inr ⟨x, mem_erase.mpr ⟨hxw.2, mem_erase.mpr ⟨hxw.1, hx⟩⟩,
        by simp [hxw.1, hxw.2, hbx]⟩

private lemma erase2_isoB_bCounts {Γ Δ : WeakLabeledGraph} {s t v w : ℕ} (hs : s ∈ Γ.verts)
    (hst : s ≠ t) (hbs : Γ.bEdge s = some t) (hbt : Γ.bEdge t = none)
    (hp : (s = v ∧ t = w) ∨ (s = w ∧ t = v)) (hV : Δ.verts = (Γ.verts.erase v).erase w)
    (hb : ∀ u, Δ.bEdge u = if u = v ∨ u = w then none else Γ.bEdge u) :
    Δ.combType.l₃ = Γ.combType.l₃ ∧ Δ.combType.k₃ = Γ.combType.k₃ - 1 := by
  classical
  have hb' : ∀ u, Δ.bEdge u = if u = s ∨ u = t then none else Γ.bEdge u := fun u ↦ by
    rw [hb]; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [rfl, by simp only [or_comm]]
  have hm : ∀ u, u ∈ Δ.verts ↔ (u ≠ s ∧ u ≠ t ∧ u ∈ Γ.verts) := fun u ↦ by
    rw [hV]; simp only [mem_erase]; rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  constructor
  · rw [combType_l₃, combType_l₃]; refine fcard_eq fun u ↦ ?_; rw [hm, hb']
    by_cases hus : u = s; · subst hus; simp [hbs, hst.symm]
    · by_cases hut : u = t; · subst hut; simp [hbt]
      · simp [hus, hut]
  · rw [combType_k₃, combType_k₃]
    refine fcard_erase ⟨hs, t, hst.symm, hbs, hbt⟩ fun u ↦ ?_; rw [hm, hb']
    by_cases hus : u = s; · subst hus; simp
    · by_cases hut : u = t; · subst hut; simp [hbt]
      · simp only [hus, hut, ne_eq, not_false_eq_true, true_and, or_self, ↓reduceIte]
        refine and_congr_right fun _ ↦ exists_congr fun z ↦ ?_; rw [hb']
        by_cases hzs : z = s
        · subst hzs; exact ⟨fun ⟨_, h, _⟩ ↦ absurd h (isoB_no_in Γ hbs hbt u),
            fun ⟨_, h, _⟩ ↦ absurd h (isoB_no_in Γ hbs hbt u)⟩
        · by_cases hzt : z = t
          · subst hzt; exact ⟨fun ⟨_, h, _⟩ ↦ absurd (Γ.bEdge_inj h hbs) hus,
              fun ⟨_, h, _⟩ ↦ absurd (Γ.bEdge_inj h hbs) hus⟩
          · simp [hzs, hzt]

/-! ### Concrete Forward Moves on `WeakLabeledGraph` -/

/-- Side condition for performing a $(\lambda_3, v, w)$-move on `Γ`. -/
def CanLambda3 (Γ : WeakLabeledGraph) (v w : ℕ) : Prop :=
  v ∈ Γ.verts ∧ w ∈ Γ.verts ∧ v ≠ w ∧ Γ.bEdge v = some v ∧ Γ.aEdge v = some w
theorem canLambda3_def (Γ : WeakLabeledGraph) (v w : ℕ) : CanLambda3 Γ v w ↔
    v ∈ Γ.verts ∧ w ∈ Γ.verts ∧ v ≠ w ∧ Γ.bEdge v = some v ∧ Γ.aEdge v = some w := Iff.rfl

/-- Apply the $(\lambda_3, v, w)$-move to `Γ`: delete `v` and add an $a$-loop at `w`. -/
def applyLambda3 (Γ : WeakLabeledGraph) (v w : ℕ) (h : CanLambda3 Γ v w) : WeakLabeledGraph :=
  have ⟨_, hw, hne, hbv, hav⟩ := h; have haw := Γ.aEdge_symm hav
  have hba : ∀ {x}, Γ.bEdge x = some v → x = v := fun hx ↦ Γ.bEdge_inj hx hbv
  let V' := Γ.verts.erase v
  let a' := fun u ↦ if u = v then none else if u = w then some w else Γ.aEdge u
  let b' := fun u ↦ if u = v then none else Γ.bEdge u
  have hw_m : w ∈ V' := mem_erase.mpr ⟨hne.symm, hw⟩
  ⟨V', fun u hu ↦ Γ.verts_pos u (mem_of_mem_erase hu), ⟨w, hw_m⟩, a', b',
    fun {u z} hu ↦ by
      dsimp only [a'] at hu; split_ifs at hu with huv huw
      · cases hu; subst huw; exact ⟨hw_m, hw_m⟩
      · exact ⟨mem_erase.mpr ⟨huv, (Γ.aEdge_mem hu).1⟩,
          mem_erase.mpr ⟨aEdge_ne hav hu huw, (Γ.aEdge_mem hu).2⟩⟩,
    fun {u z} hu ↦ by
      dsimp only [a'] at hu ⊢; split_ifs at hu with huv huw
      · cases hu; subst huw; simp [hne.symm]
      · simp [aEdge_ne hav hu huw, aEdge_ne haw hu huv, Γ.aEdge_symm hu],
    fun {u z} hu ↦ by
      dsimp only [b'] at hu; split_ifs at hu with huv
      exact ⟨mem_erase.mpr ⟨huv, (Γ.bEdge_mem hu).1⟩,
        mem_erase.mpr ⟨fun hz ↦ huv (hba (hz ▸ hu)), (Γ.bEdge_mem hu).2⟩⟩,
    fun h₁ h₂ ↦ by dsimp only [b'] at h₁ h₂; split_ifs at h₁ h₂; exact Γ.bEdge_inj h₁ h₂,
    fun {x _ z} h₁ h₂ ↦ by
      dsimp only [b'] at h₁ h₂ ⊢; split_ifs at h₁ h₂ with hxv; have htri := Γ.bEdge_tri h₁ h₂
      have hzv : z ≠ v := fun hz ↦ hxv (Option.some.inj (hbv.symm.trans (hz ▸ htri))).symm
      simp [hzv, htri],
    conn_bypass Γ.aEdge_symm Γ.connected (erase_subset v Γ.verts)
      (fun {x y} hx hy hadj ↦ by
        have hxv := (mem_erase.mp hx).1; have hyv := (mem_erase.mp hy).1
        rw [natAdj_iff] at hadj; rcases hadj with ha | hb | hb
        · exact rtg_a (by simp [a', hxv,
            show x ≠ w from fun h ↦ hyv (Option.some.inj (haw.symm.trans (h ▸ ha))).symm, ha])
        · exact rtg_b (by simp [b', hxv, hb])
        · exact rtg_bi (by simp [b', hyv, hb]))
      (fun {x y} hx hy ⟨z₁, hz₁, hxz₁⟩ ⟨z₂, hz₂, hyz₂⟩ ↦ by
        have heq : ∀ {t z}, t ∈ V' → z ∉ V' → NatAdj Γ.aEdge Γ.bEdge t z → t = w :=
          fun ht hz htz ↦ by
            have htv := (mem_erase.mp ht).1
            rw [natAdj_iff] at htz; rcases htz with ha | hb | hb
            · exact (Option.some.inj (hav.symm.trans
                (Γ.aEdge_symm (eq_ne1 hz (Γ.aEdge_mem ha).2 ▸ ha)))).symm
            · exact absurd (hba (eq_ne1 hz (Γ.bEdge_mem hb).2 ▸ hb)) htv
            · exact absurd
                (Option.some.inj (hbv.symm.trans (eq_ne1 hz (Γ.bEdge_mem hb).1 ▸ hb))).symm htv
        rw [heq hx hz₁ hxz₁, heq hy hz₂ hyz₂]),
    fun u hu ↦ by
      have huv := (mem_erase.mp hu).1; dsimp only [a']
      by_cases huw : u = w; · subst huw; simp [hne.symm]
      · simp [huv, huw, Γ.hasA u (mem_of_mem_erase hu)],
    fun u hu ↦ by
      have huv := (mem_erase.mp hu).1
      rcases Γ.hasB u (mem_of_mem_erase hu) with hb | ⟨x, hx, hbx⟩
      · exact Or.inl (by simp [b', huv, hb])
      · have hxv : x ≠ v := fun h ↦ huv (Option.some.inj (hbv.symm.trans (h ▸ hbx))).symm
        exact Or.inr ⟨x, mem_erase.mpr ⟨hxv, hx⟩, by simp [b', hxv, hbx]⟩⟩

@[simp] theorem applyLambda3_verts (Γ : WeakLabeledGraph) (v w : ℕ) (h : CanLambda3 Γ v w) :
    (applyLambda3 Γ v w h).verts = Γ.verts.erase v := by rfl
@[simp] theorem applyLambda3_aEdge (Γ : WeakLabeledGraph) (v w : ℕ) (h : CanLambda3 Γ v w)
    (u : ℕ) : (applyLambda3 Γ v w h).aEdge u =
      if u = v then none else if u = w then some w else Γ.aEdge u := by rfl
@[simp] theorem applyLambda3_bEdge (Γ : WeakLabeledGraph) (v w : ℕ) (h : CanLambda3 Γ v w)
    (u : ℕ) : (applyLambda3 Γ v w h).bEdge u = if u = v then none else Γ.bEdge u := by rfl

theorem applyLambda3_combType (Γ : WeakLabeledGraph) (v w : ℕ) (h : CanLambda3 Γ v w) :
    (applyLambda3 Γ v w h).combType = tauAddLambda3 Γ.combType := by
  classical
  have ⟨hv, hw, hne, hbv, hav⟩ := h; have haw := Γ.aEdge_symm hav; set Δ := applyLambda3 Γ v w h
  have hn : Δ.verts.card = Γ.verts.card - 1 := card_erase_of_mem hv
  have hl2 : Δ.combType.l₂ = Γ.combType.l₂ + 1 := by
    rw [combType_l₂, combType_l₂]
    refine fcard_ins (fun _ h ↦ hne (Option.some.inj (haw.symm.trans h))) fun u ↦ ?_
    simp only [Δ, applyLambda3_verts, applyLambda3_aEdge, mem_erase]
    by_cases huv : u = v; · subst huv; simp [hne.symm, hav, hne]
    · by_cases huw : u = w; · subst huw; simp [hne.symm, hw]
      · simp [huv, huw]
  have hl3 : Δ.combType.l₃ = Γ.combType.l₃ - 1 := by
    rw [combType_l₃, combType_l₃]; refine fcard_erase ⟨hv, hbv⟩ fun u ↦ ?_
    simp only [Δ, applyLambda3_verts, applyLambda3_bEdge, mem_erase]
    by_cases huv : u = v <;> simp [huv]
  have hk3 : Δ.combType.k₃ = Γ.combType.k₃ := by
    rw [combType_k₃, combType_k₃]; refine fcard_eq fun u ↦ ?_
    simp only [Δ, applyLambda3_verts, applyLambda3_bEdge, mem_erase]
    by_cases huv : u = v; · subst huv; simp [hbv]
    · simp only [huv, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
      refine and_congr_right fun _ ↦ exists_congr fun z ↦ ?_
      by_cases hzv : z = v
      · subst hzv; exact ⟨fun ⟨_, h, _⟩ ↦ absurd (Γ.bEdge_inj h hbv) huv,
          fun ⟨_, h, _⟩ ↦ absurd (Γ.bEdge_inj h hbv) huv⟩
      · simp [hzv]
  have h1 := Γ.two_mul_k₂_add_l₂; have h2 := Δ.two_mul_k₂_add_l₂; have hc := card2 hv hw hne
  ext <;> simp only [tauAddLambda3, combType_n] <;> omega

/-- Every $b$-loop in a graph of size $n \ge 2$ admits a unique $(\lambda_3, v, w)$-move. -/
theorem canLambda3_of_bLoop {Γ : WeakLabeledGraph} (hn : 2 ≤ Γ.verts.card) {v : ℕ}
    (hv : v ∈ Γ.verts) (hbv : Γ.bEdge v = some v) : ∃ w, CanLambda3 Γ v w := by
  have ha := Γ.hasA v hv; cases h : Γ.aEdge v with
  | none => rw [h] at ha; simp at ha
  | some w =>
    refine ⟨w, hv, (Γ.aEdge_mem h).2, fun hvw ↦ ?_, hbv, h⟩; subst hvw
    have hex : ∃ y ∈ Γ.verts, y ∉ ({v} : Finset ℕ) := by
      by_contra hall; push Not at hall
      have hle := card_le_card (show Γ.verts ⊆ {v} from fun y hy ↦ hall y hy)
      simp at hle; omega
    rcases hex with ⟨y₀, hy₀V, hy₀⟩
    rcases exists_adj_out Γ (mem_singleton_self v) hv hy₀V hy₀ with ⟨x, hx, y, _, hy, hxy⟩
    rw [mem_singleton] at hx hy; subst hx; rw [natAdj_iff] at hxy
    rcases hxy with ha' | hb' | hb'
    · exact hy (Option.some.inj (h.symm.trans ha')).symm
    · exact hy (Option.some.inj (hbv.symm.trans hb')).symm
    · exact hy (Γ.bEdge_inj hb' hbv)

/-- Side condition for performing a $(\lambda_{2,1}, v, w')$-move on `Γ`. -/
def CanLambda21 (Γ : WeakLabeledGraph) (v w w' : ℕ) : Prop :=
  v ∈ Γ.verts ∧ w ∈ Γ.verts ∧ w' ∈ Γ.verts ∧ v ≠ w ∧ w ≠ w' ∧ w' ≠ v ∧
    Γ.aEdge v = some v ∧ Γ.bEdge w = some v ∧ Γ.bEdge v = some w' ∧ Γ.bEdge w' = some w
theorem canLambda21_def (Γ : WeakLabeledGraph) (v w w' : ℕ) : CanLambda21 Γ v w w' ↔
    v ∈ Γ.verts ∧ w ∈ Γ.verts ∧ w' ∈ Γ.verts ∧ v ≠ w ∧ w ≠ w' ∧ w' ≠ v ∧
      Γ.aEdge v = some v ∧ Γ.bEdge w = some v ∧ Γ.bEdge v = some w' ∧
      Γ.bEdge w' = some w := Iff.rfl

/-- Apply the $(\lambda_{2,1}, v, w')$-move to `Γ`: delete `v` and its incident edges. -/
def applyLambda21 (Γ : WeakLabeledGraph) (v w w' : ℕ) (h : CanLambda21 Γ v w w') :
    WeakLabeledGraph :=
  have ⟨_, hw, hw', hvw, hww', hw'v, hav, hbw, hbv, hbw'⟩ := h
  let V' := Γ.verts.erase v
  let a' := fun u ↦ if u = v then none else Γ.aEdge u
  let b' := fun u ↦ if u = v ∨ u = w then none else Γ.bEdge u
  ⟨V', fun u hu ↦ Γ.verts_pos u (mem_of_mem_erase hu), ⟨w, mem_erase.mpr ⟨hvw.symm, hw⟩⟩, a', b',
    fun {u z} hu ↦ by
      dsimp only [a'] at hu; split_ifs at hu with huv
      exact ⟨mem_erase.mpr ⟨huv, (Γ.aEdge_mem hu).1⟩,
        mem_erase.mpr ⟨aEdge_ne hav hu huv, (Γ.aEdge_mem hu).2⟩⟩,
    fun {u z} hu ↦ by
      dsimp only [a'] at hu ⊢; split_ifs at hu with huv
      simp [aEdge_ne hav hu huv, Γ.aEdge_symm hu],
    fun {u z} hu ↦ by
      dsimp only [b'] at hu; split_ifs at hu with hvwu; push Not at hvwu
      exact ⟨mem_erase.mpr ⟨hvwu.1, (Γ.bEdge_mem hu).1⟩,
        mem_erase.mpr ⟨fun hz ↦ hvwu.2 (Γ.bEdge_inj (hz ▸ hu) hbw), (Γ.bEdge_mem hu).2⟩⟩,
    fun h₁ h₂ ↦ by dsimp only [b'] at h₁ h₂; split_ifs at h₁ h₂; exact Γ.bEdge_inj h₁ h₂,
    fun {_ _ z} h₁ h₂ ↦ by
      dsimp only [b'] at h₁ h₂ ⊢; split_ifs at h₁ h₂ with hxv hyv; push Not at hxv hyv
      have htri := Γ.bEdge_tri h₁ h₂
      simp [show z ≠ v from fun hz ↦ hyv.2 (Γ.bEdge_inj (hz ▸ h₂) hbw),
        show z ≠ w from fun hz ↦ hxv.1 (Option.some.inj (hbw.symm.trans (hz ▸ htri))).symm, htri],
    conn_bypass Γ.aEdge_symm Γ.connected (erase_subset v Γ.verts)
      (fun {x y} hx hy hadj ↦ by
        have hxv := (mem_erase.mp hx).1; have hyv := (mem_erase.mp hy).1
        rw [natAdj_iff] at hadj; rcases hadj with ha | hb | hb
        · exact rtg_a (by simp [a', hxv, ha])
        · exact rtg_b (by simp [b', hxv,
            show x ≠ w from fun h ↦ hyv (Option.some.inj (hbw.symm.trans (h ▸ hb))).symm, hb])
        · exact rtg_bi (by simp [b', hyv,
            show y ≠ w from fun h ↦ hxv (Option.some.inj (hbw.symm.trans (h ▸ hb))).symm, hb]))
      (fun {x y} hx hy ⟨z₁, hz₁, hxz₁⟩ ⟨z₂, hz₂, hyz₂⟩ ↦ by
        have hpair : ∀ {t z}, t ∈ V' → z ∉ V' → NatAdj Γ.aEdge Γ.bEdge t z → t = w ∨ t = w' := by
          intro t z ht hz htz; have htv := (mem_erase.mp ht).1
          rw [natAdj_iff] at htz; rcases htz with ha | hb | hb
          · exact absurd (Option.some.inj (hav.symm.trans
              (Γ.aEdge_symm (eq_ne1 hz (Γ.aEdge_mem ha).2 ▸ ha)))).symm htv
          · exact Or.inl (Γ.bEdge_inj (eq_ne1 hz (Γ.bEdge_mem hb).2 ▸ hb) hbw)
          · exact Or.inr
              (Option.some.inj (hbv.symm.trans (eq_ne1 hz (Γ.bEdge_mem hb).1 ▸ hb))).symm
        have hbw'_n : b' w' = some w := by simp [b', hw'v, hww'.symm, hbw']
        rcases hpair hx hz₁ hxz₁ with rfl | rfl <;> rcases hpair hy hz₂ hyz₂ with rfl | rfl
        exacts [.refl, rtg_bi hbw'_n, rtg_b hbw'_n, .refl]),
    fun u hu ↦ by simp [a', (mem_erase.mp hu).1, Γ.hasA u (mem_of_mem_erase hu)],
    fun u hu ↦ by
      have huv := (mem_erase.mp hu).1
      have hbw'_n : b' w' = some w := by simp [b', hw'v, hww'.symm, hbw']
      by_cases huw : u = w; · subst huw; exact Or.inr ⟨w', mem_erase.mpr ⟨hw'v, hw'⟩, hbw'_n⟩
      · rcases Γ.hasB u (mem_of_mem_erase hu) with hb | ⟨x, hx, hbx⟩
        · exact Or.inl (by simp [b', huv, huw, hb])
        · by_cases hxv : x = v
          · subst hxv; rw [(Option.some.inj (hbv.symm.trans hbx)).symm]
            exact Or.inl (by simp [hbw'_n])
          · exact Or.inr ⟨x, mem_erase.mpr ⟨hxv, hx⟩, by simp [b', hxv,
              show x ≠ w from fun h ↦ huv (Option.some.inj (hbw.symm.trans (h ▸ hbx))).symm, hbx]⟩⟩

@[simp] theorem applyLambda21_verts (Γ : WeakLabeledGraph) (v w w' : ℕ)
    (h : CanLambda21 Γ v w w') :
    (applyLambda21 Γ v w w' h).verts = Γ.verts.erase v := by rfl
@[simp] theorem applyLambda21_aEdge (Γ : WeakLabeledGraph) (v w w' : ℕ)
    (h : CanLambda21 Γ v w w') (u : ℕ) :
    (applyLambda21 Γ v w w' h).aEdge u = if u = v then none else Γ.aEdge u := by rfl
@[simp] theorem applyLambda21_bEdge (Γ : WeakLabeledGraph) (v w w' : ℕ)
    (h : CanLambda21 Γ v w w') (u : ℕ) :
    (applyLambda21 Γ v w w' h).bEdge u = if u = v ∨ u = w then none else Γ.bEdge u := by rfl

theorem applyLambda21_combType (Γ : WeakLabeledGraph) (v w w' : ℕ) (h : CanLambda21 Γ v w w') :
    (applyLambda21 Γ v w w' h).combType = tauAddLambda21 Γ.combType := by
  classical
  have ⟨hv, _, hw', hvw, hww', hw'v, hav, hbw, hbv, hbw'⟩ := h
  set Δ := applyLambda21 Γ v w w' h
  have hn : Δ.verts.card = Γ.verts.card - 1 := card_erase_of_mem hv
  have hl2 : Δ.combType.l₂ = Γ.combType.l₂ - 1 := by
    rw [combType_l₂, combType_l₂]; refine fcard_erase ⟨hv, hav⟩ fun u ↦ ?_
    simp only [Δ, applyLambda21_verts, applyLambda21_aEdge, mem_erase]
    by_cases huv : u = v <;> simp [huv]
  have hl3 : Δ.combType.l₃ = Γ.combType.l₃ := by
    rw [combType_l₃, combType_l₃]; refine fcard_eq fun u ↦ ?_
    simp only [Δ, applyLambda21_verts, applyLambda21_bEdge, mem_erase]
    by_cases huv : u = v; · subst huv; simp [hbv, hw'v]
    · by_cases huw : u = w; · subst huw; simp [hbw, hvw]
      · simp [huv, huw]
  have hk3 : Δ.combType.k₃ = Γ.combType.k₃ + 1 := by
    rw [combType_k₃, combType_k₃]
    refine fcard_ins (w := w') (fun _ ⟨z, _, hbz, hzn⟩ ↦ by
      rw [Option.some.inj (hbw'.symm.trans hbz).symm, hbw] at hzn; simp at hzn) fun u ↦ ?_
    simp only [Δ, applyLambda21_verts, applyLambda21_bEdge, mem_erase]
    by_cases huv : u = v
    · subst huv; simp only [ne_eq, not_true_eq_false, false_and, hw'v.symm, false_or, false_iff,
        not_and]; intro _; rintro ⟨z, _, hbz, hzn⟩
      rw [Option.some.inj (hbv.symm.trans hbz).symm, hbw'] at hzn; simp at hzn
    · by_cases huw : u = w
      · subst huw; simp only [hvw.symm, ne_eq, not_false_eq_true, or_true, ↓reduceIte,
          reduceCtorEq, false_and, exists_false, and_false, hww', false_or, false_iff, not_and]
        intro _; rintro ⟨z, _, hbz, hzn⟩
        rw [Option.some.inj (hbw.symm.trans hbz).symm, hbv] at hzn; simp at hzn
      · by_cases huw' : u = w'
        · subst huw'; simp only [hw'v, ne_eq, not_false_eq_true, hw', and_self, hww'.symm,
            or_self, ↓reduceIte, true_and, true_or, iff_true]; exact ⟨w, hww', hbw', by simp⟩
        · simp only [huv, ne_eq, not_false_eq_true, true_and, huw, or_self, ↓reduceIte, huw',
            false_or]
          refine and_congr_right fun _ ↦ exists_congr fun z ↦ ?_
          by_cases hzv : z = v
          · subst hzv; exact ⟨fun ⟨_, h, _⟩ ↦ absurd (Γ.bEdge_inj h hbw) huw,
              fun ⟨_, h, _⟩ ↦ absurd (Γ.bEdge_inj h hbw) huw⟩
          · by_cases hzw : z = w
            · subst hzw; exact ⟨fun ⟨_, h, _⟩ ↦ absurd (Γ.bEdge_inj h hbw') huw',
                fun ⟨_, h, _⟩ ↦ absurd (Γ.bEdge_inj h hbw') huw'⟩
            · simp [hzv, hzw]
  have h1 := Γ.two_mul_k₂_add_l₂; have h2 := Δ.two_mul_k₂_add_l₂
  have hl2p : 1 ≤ Γ.combType.l₂ := by
    rw [combType_l₂]; exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hav⟩⟩
  ext <;> simp only [tauAddLambda21, combType_n] <;> omega

/-- Side condition for performing a $\lambda_{2,2}$-move on `Γ`. -/
def CanLambda22 (Γ : WeakLabeledGraph) (v w w' : ℕ) (dir : Bool) : Prop :=
  v ∈ Γ.verts ∧ w ∈ Γ.verts ∧ w' ∈ Γ.verts ∧ v ≠ w ∧ w ≠ w' ∧ w' ≠ v ∧
    Γ.aEdge v = some v ∧ Γ.aEdge w = some w' ∧
    if dir then Γ.bEdge v = some w ∧ Γ.bEdge w = none else Γ.bEdge w = some v ∧ Γ.bEdge v = none
theorem canLambda22_def (Γ : WeakLabeledGraph) (v w w' : ℕ) (dir : Bool) :
    CanLambda22 Γ v w w' dir ↔
      v ∈ Γ.verts ∧ w ∈ Γ.verts ∧ w' ∈ Γ.verts ∧ v ≠ w ∧ w ≠ w' ∧ w' ≠ v ∧
        Γ.aEdge v = some v ∧ Γ.aEdge w = some w' ∧
        if dir then Γ.bEdge v = some w ∧ Γ.bEdge w = none
        else Γ.bEdge w = some v ∧ Γ.bEdge v = none := Iff.rfl

/-- Apply a $\lambda_{2,2}$-move to `Γ`: delete `v, w` and add an $a$-loop at `w'`. -/
def applyLambda22 (Γ : WeakLabeledGraph) (v w w' : ℕ) (dir : Bool)
    (h : CanLambda22 Γ v w w' dir) : WeakLabeledGraph :=
  have ⟨_, _, hw', _, hww', hw'v, hav, haw, hbdir⟩ := h; have haw' := Γ.aEdge_symm haw
  have hbI : ∀ {x y}, Γ.bEdge x = some y → (x ≠ v ∧ x ≠ w) → y ≠ v ∧ y ≠ w :=
    fun hxy ⟨hxv, hxw⟩ ↦ by
      cases dir with
      | true => simp only [↓reduceIte] at hbdir
                exact ⟨fun h ↦ isoB_no_in Γ hbdir.1 hbdir.2 _ (h ▸ hxy),
                  fun h ↦ hxv (Γ.bEdge_inj (h ▸ hxy) hbdir.1)⟩
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hbdir
                 exact ⟨fun h ↦ hxw (Γ.bEdge_inj (h ▸ hxy) hbdir.1),
                   fun h ↦ isoB_no_in Γ hbdir.1 hbdir.2 _ (h ▸ hxy)⟩
  have hbO : ∀ {x y}, Γ.bEdge x = some y → (x = v ∨ x = w) → y = v ∨ y = w := fun hxy hx ↦ by
    cases dir with
    | true => simp only [↓reduceIte] at hbdir; rcases hx with rfl | rfl
              · exact Or.inr (Option.some.inj (hbdir.1.symm.trans hxy)).symm
              · rw [hbdir.2] at hxy; simp at hxy
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at hbdir; rcases hx with rfl | rfl
               · rw [hbdir.2] at hxy; simp at hxy
               · exact Or.inl (Option.some.inj (hbdir.1.symm.trans hxy)).symm
  have hok := bErase2_ok hbI hbO
  let V' := (Γ.verts.erase v).erase w
  let a' := fun u ↦ if u = v ∨ u = w then none else if u = w' then some w' else Γ.aEdge u
  let b' := fun u ↦ if u = v ∨ u = w then none else Γ.bEdge u
  have hw'_m : w' ∈ V' := mem_erase.mpr ⟨hww'.symm, mem_erase.mpr ⟨hw'v, hw'⟩⟩
  ⟨V', fun u hu ↦ Γ.verts_pos u (mem_of_mem_erase (mem_of_mem_erase hu)), ⟨w', hw'_m⟩, a', b',
    fun {u z} hu ↦ by
      dsimp only [a'] at hu; split_ifs at hu with huvw huw'
      · cases hu; subst huw'; exact ⟨hw'_m, hw'_m⟩
      · push Not at huvw
        exact ⟨mem_erase.mpr ⟨huvw.2, mem_erase.mpr ⟨huvw.1, (Γ.aEdge_mem hu).1⟩⟩,
          mem_erase.mpr ⟨aEdge_ne haw hu huw',
            mem_erase.mpr ⟨aEdge_ne hav hu huvw.1, (Γ.aEdge_mem hu).2⟩⟩⟩,
    fun {u z} hu ↦ by
      dsimp only [a'] at hu ⊢; split_ifs at hu with huvw huw'
      · cases hu; subst huw'; simp [hw'v, hww'.symm]
      · push Not at huvw
        simp [aEdge_ne hav hu huvw.1, aEdge_ne haw hu huw', aEdge_ne haw' hu huvw.2,
          Γ.aEdge_symm hu],
    hok.1, hok.2.1, hok.2.2.1,
    conn_bypass Γ.aEdge_symm Γ.connected ((erase_subset w _).trans (erase_subset v Γ.verts))
      (fun {x y} hx hy hadj ↦ by
        have hxw := (mem_erase.mp hx).1; have hxv := (mem_erase.mp (mem_erase.mp hx).2).1
        have hyw := (mem_erase.mp hy).1; have hyv := (mem_erase.mp (mem_erase.mp hy).2).1
        rw [natAdj_iff] at hadj; rcases hadj with ha | hb | hb
        · exact rtg_a (by simp [a', hxv, hxw,
            show x ≠ w' from fun h ↦ hyw (Option.some.inj (haw'.symm.trans (h ▸ ha))).symm, ha])
        · exact rtg_b (by simp [b', hxv, hxw, hb])
        · exact rtg_bi (by simp [b', hyv, hyw, hb]))
      (fun {x y} hx hy ⟨z₁, hz₁, hxz₁⟩ ⟨z₂, hz₂, hyz₂⟩ ↦ by
        have heq : ∀ {t z}, t ∈ V' → z ∉ V' → NatAdj Γ.aEdge Γ.bEdge t z → t = w' :=
          fun ht hz htz ↦ by
            have htw := (mem_erase.mp ht).1; have htv := (mem_erase.mp (mem_erase.mp ht).2).1
            rw [natAdj_iff] at htz; rcases htz with ha | hb | hb
            · rcases eq_ne2 hz (Γ.aEdge_mem ha).2 with rfl | rfl
              · exact absurd (Option.some.inj (hav.symm.trans (Γ.aEdge_symm ha))).symm htv
              · exact (Option.some.inj (haw.symm.trans (Γ.aEdge_symm ha))).symm
            · rcases eq_ne2 hz (Γ.bEdge_mem hb).2 with rfl | rfl
              exacts [absurd rfl (hbI hb ⟨htv, htw⟩).1, absurd rfl (hbI hb ⟨htv, htw⟩).2]
            · rcases hbO hb (eq_ne2 hz (Γ.bEdge_mem hb).1) with rfl | rfl
              exacts [absurd rfl htv, absurd rfl htw]
        rw [heq hx hz₁ hxz₁, heq hy hz₂ hyz₂]),
    fun u hu ↦ by
      have huw := (mem_erase.mp hu).1; have huv := (mem_erase.mp (mem_erase.mp hu).2).1
      dsimp only [a']; by_cases huw' : u = w'; · subst huw'; simp [hw'v, hww'.symm]
      · simp [huv, huw, huw', Γ.hasA u (mem_of_mem_erase (mem_of_mem_erase hu))],
    hok.2.2.2⟩

@[simp] theorem applyLambda22_verts (Γ : WeakLabeledGraph) (v w w' : ℕ) (dir : Bool)
    (h : CanLambda22 Γ v w w' dir) :
    (applyLambda22 Γ v w w' dir h).verts = (Γ.verts.erase v).erase w := by rfl
@[simp] theorem applyLambda22_aEdge (Γ : WeakLabeledGraph) (v w w' : ℕ) (dir : Bool)
    (h : CanLambda22 Γ v w w' dir) (u : ℕ) : (applyLambda22 Γ v w w' dir h).aEdge u =
      if u = v ∨ u = w then none else if u = w' then some w' else Γ.aEdge u := by rfl
@[simp] theorem applyLambda22_bEdge (Γ : WeakLabeledGraph) (v w w' : ℕ) (dir : Bool)
    (h : CanLambda22 Γ v w w' dir) (u : ℕ) :
    (applyLambda22 Γ v w w' dir h).bEdge u = if u = v ∨ u = w then none else Γ.bEdge u := by rfl

theorem applyLambda22_combType (Γ : WeakLabeledGraph) (v w w' : ℕ) (dir : Bool)
    (h : CanLambda22 Γ v w w' dir) :
    (applyLambda22 Γ v w w' dir h).combType = tauAddLambda22 Γ.combType := by
  classical
  have ⟨hv, hw, hw', hvw, hww', hw'v, hav, haw, hbdir⟩ := h; have haw' := Γ.aEdge_symm haw
  set Δ := applyLambda22 Γ v w w' dir h
  have hn : Δ.verts.card = Γ.verts.card - 2 := by
    rw [applyLambda22_verts, card_erase_of_mem (mem_erase.mpr ⟨hvw.symm, hw⟩), card_erase_of_mem hv]
    omega
  have hl2 : Δ.combType.l₂ = Γ.combType.l₂ := by
    rw [combType_l₂, combType_l₂]
    have hfilt : (Δ.verts.filter fun u ↦ Δ.aEdge u = some u) =
        insert w' ((Γ.verts.filter fun u ↦ Γ.aEdge u = some u).erase v) := by
      ext u
      simp only [Δ, applyLambda22_verts, applyLambda22_aEdge, mem_filter, mem_erase, mem_insert]
      by_cases huv : u = v; · subst huv; simp [hw'v.symm]
      · by_cases huw : u = w; · subst huw; simp [hww'.symm, haw, hww']
        · by_cases huw' : u = w'; · subst huw'; simp [hw'v, hww'.symm, hw']
          · simp [huv, huw, huw']
    have hv_in : v ∈ (Γ.verts.filter fun u ↦ Γ.aEdge u = some u) := mem_filter.mpr ⟨hv, hav⟩
    rw [hfilt, card_insert_of_notMem (by simp [haw', hww']), card_erase_of_mem hv_in]
    have := card_pos.mpr ⟨v, hv_in⟩; omega
  have ⟨hl3, hk3⟩ : Δ.combType.l₃ = Γ.combType.l₃ ∧ Δ.combType.k₃ = Γ.combType.k₃ - 1 := by
    cases dir with
    | true =>
      simp only [↓reduceIte] at hbdir
      exact erase2_isoB_bCounts hv hvw hbdir.1 hbdir.2 (Or.inl ⟨rfl, rfl⟩) rfl (fun _ ↦ rfl)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbdir
      exact erase2_isoB_bCounts hw hvw.symm hbdir.1 hbdir.2 (Or.inr ⟨rfl, rfl⟩) rfl (fun _ ↦ rfl)
  have h1 := Γ.two_mul_k₂_add_l₂; have h2 := Δ.two_mul_k₂_add_l₂
  have h3 := card3 hv hw hw' hvw hww' hw'v
  ext <;> simp only [tauAddLambda22, combType_n] <;> omega

/-- Partition lemma for $a$-loops in graphs of size $n \ge 3$: every $a$-loop vertex `v` admits
either a $\lambda_{2,1}$-move or a $\lambda_{2,2}$-move, and never both. -/
theorem aLoop_partition_lambda2 {Γ : WeakLabeledGraph} (hn : 3 ≤ Γ.verts.card) {v : ℕ}
    (hv : v ∈ Γ.verts) (hav : Γ.aEdge v = some v) :
    ((∃ w w', CanLambda21 Γ v w w') ∨ (∃ w w' dir, CanLambda22 Γ v w w' dir)) ∧
    ¬ ((∃ w w', CanLambda21 Γ v w w') ∧ (∃ w w' dir, CanLambda22 Γ v w w' dir)) := by
  constructor
  · have hno_bloop : Γ.bEdge v ≠ some v := fun hbv ↦ by
      rcases canLambda3_of_bLoop (by omega) hv hbv with ⟨w, hcan⟩
      exact hcan.2.2.1 (Option.some.inj (hav.symm.trans hcan.2.2.2.2))
    have hex2 : ∀ {u}, v ≠ u → ∃ y ∈ Γ.verts, y ∉ ({v, u} : Finset ℕ) := fun {u} hvu ↦ by
      by_contra hall; push Not at hall
      have hc := card_le_card (show Γ.verts ⊆ {v, u} from fun y hy ↦ hall y hy)
      rw [card_pair hvu] at hc; omega
    cases hbv : Γ.bEdge v with
    | some u =>
      have hu := (Γ.bEdge_mem hbv).2; have hvu : v ≠ u := fun h ↦ hno_bloop (h ▸ hbv)
      cases hbu : Γ.bEdge u with
      | some z =>
        have hzv := Γ.bEdge_tri hbv hbu
        exact Or.inl ⟨z, u, hv, (Γ.bEdge_mem hbu).2, hu, fun h ↦ hno_bloop (h ▸ hzv),
          fun h ↦ hvu (Γ.bEdge_inj hbv (h ▸ hbu)), hvu.symm, hav, hzv, hbv, hbu⟩
      | none =>
        rcases hex2 hvu with ⟨y₀, hy₀V, hy₀⟩
        rcases exists_adj_out Γ (mem_insert_self v {u}) hv hy₀V hy₀ with ⟨x, hx, y, hyV, hy, hxy⟩
        simp only [mem_insert, mem_singleton] at hx hy; push Not at hy
        rw [natAdj_iff] at hxy; rcases hx with rfl | rfl
        · rcases hxy with ha | hb | hb
          · exact absurd (Option.some.inj (hav.symm.trans ha)).symm hy.1
          · exact absurd (Option.some.inj (hbv.symm.trans hb)).symm hy.2
          · exact absurd hb (isoB_no_in Γ hbv hbu y)
        · rcases hxy with ha | hb | hb
          · exact Or.inr ⟨x, y, true, hv, hu, hyV, hvu, hy.2.symm, hy.1, hav, ha,
              by simp [hbv, hbu]⟩
          · rw [hbu] at hb; simp at hb
          · exact absurd (Γ.bEdge_inj hb hbv) hy.1
    | none =>
      rcases Γ.hasB v hv with hb | ⟨u, hu, hbu⟩
      · rw [hbv] at hb; simp at hb
      · have hvu : v ≠ u := fun h ↦ by subst h; rw [hbv] at hbu; simp at hbu
        rcases hex2 hvu with ⟨y₀, hy₀V, hy₀⟩
        rcases exists_adj_out Γ (mem_insert_self v {u}) hv hy₀V hy₀ with ⟨x, hx, y, hyV, hy, hxy⟩
        simp only [mem_insert, mem_singleton] at hx hy; push Not at hy
        rw [natAdj_iff] at hxy; rcases hx with rfl | rfl
        · rcases hxy with ha | hb | hb
          · exact absurd (Option.some.inj (hav.symm.trans ha)).symm hy.1
          · rw [hbv] at hb; simp at hb
          · exact absurd (Γ.bEdge_inj hb hbu) hy.2
        · rcases hxy with ha | hb | hb
          · exact Or.inr ⟨x, y, false, hv, hu, hyV, hvu, hy.2.symm, hy.1, hav, ha,
              by simp [hbu, hbv]⟩
          · exact absurd (Option.some.inj (hbu.symm.trans hb)).symm hy.1
          · exact absurd hb (isoB_no_in Γ hbu hbv y)
  · rintro ⟨⟨w₁, w₁', h21⟩, ⟨w₂, w₂', dir, h22⟩⟩
    have hbv1 := h21.2.2.2.2.2.2.2.2.1; have hbw1' := h21.2.2.2.2.2.2.2.2.2
    have hbdir := h22.2.2.2.2.2.2.2.2; cases dir with
    | true =>
      simp only [↓reduceIte] at hbdir
      rw [Option.some.inj (hbv1.symm.trans hbdir.1), hbdir.2] at hbw1'; simp at hbw1'
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbdir; rw [hbdir.2] at hbv1; simp at hbv1

/-- Side condition for performing a $(\kappa_3, v \to w, v', w')$-move on `Γ`. -/
def CanKappa3 (Γ : WeakLabeledGraph) (v w v' w' : ℕ) : Prop :=
  v ∈ Γ.verts ∧ w ∈ Γ.verts ∧ v' ∈ Γ.verts ∧ w' ∈ Γ.verts ∧
    v ≠ w ∧ v ≠ v' ∧ v ≠ w' ∧ w ≠ v' ∧ w ≠ w' ∧ v' ≠ w' ∧
    Γ.bEdge v = some w ∧ Γ.bEdge w = none ∧ Γ.aEdge v = some v' ∧ Γ.aEdge w = some w'
theorem canKappa3_def (Γ : WeakLabeledGraph) (v w v' w' : ℕ) : CanKappa3 Γ v w v' w' ↔
    v ∈ Γ.verts ∧ w ∈ Γ.verts ∧ v' ∈ Γ.verts ∧ w' ∈ Γ.verts ∧
      v ≠ w ∧ v ≠ v' ∧ v ≠ w' ∧ w ≠ v' ∧ w ≠ w' ∧ v' ≠ w' ∧
      Γ.bEdge v = some w ∧ Γ.bEdge w = none ∧ Γ.aEdge v = some v' ∧
      Γ.aEdge w = some w' := Iff.rfl

/-- Apply the $(\kappa_3, v \to w, v', w')$-move to `Γ`: delete `v, w` and join `v', w'`. -/
def applyKappa3 (Γ : WeakLabeledGraph) (v w v' w' : ℕ) (h : CanKappa3 Γ v w v' w') :
    WeakLabeledGraph :=
  have ⟨_, _, hv', hw', _, hvv', hvw', hwv', hww', hv'w', hbv, hbw, hav, haw⟩ := h
  have hav' := Γ.aEdge_symm hav; have haw' := Γ.aEdge_symm haw
  have hbI : ∀ {x y}, Γ.bEdge x = some y → (x ≠ v ∧ x ≠ w) → y ≠ v ∧ y ≠ w := fun hxy ⟨hxv, _⟩ ↦
    ⟨fun h ↦ isoB_no_in Γ hbv hbw _ (h ▸ hxy), fun h ↦ hxv (Γ.bEdge_inj (h ▸ hxy) hbv)⟩
  have hbO : ∀ {x y}, Γ.bEdge x = some y → (x = v ∨ x = w) → y = v ∨ y = w := fun hxy hx ↦ by
    rcases hx with rfl | rfl
    · exact Or.inr (Option.some.inj (hbv.symm.trans hxy)).symm
    · rw [hbw] at hxy; simp at hxy
  have hok := bErase2_ok hbI hbO
  let V' := (Γ.verts.erase v).erase w
  let a' := fun u ↦ if u = v ∨ u = w then none else if u = v' then some w'
    else if u = w' then some v' else Γ.aEdge u
  let b' := fun u ↦ if u = v ∨ u = w then none else Γ.bEdge u
  have hv'_m : v' ∈ V' := mem_erase.mpr ⟨hwv'.symm, mem_erase.mpr ⟨hvv'.symm, hv'⟩⟩
  have hw'_m : w' ∈ V' := mem_erase.mpr ⟨hww'.symm, mem_erase.mpr ⟨hvw'.symm, hw'⟩⟩
  ⟨V', fun u hu ↦ Γ.verts_pos u (mem_of_mem_erase (mem_of_mem_erase hu)), ⟨v', hv'_m⟩, a', b',
    fun {u z} hu ↦ by
      dsimp only [a'] at hu; split_ifs at hu with huvw huv' huw'
      · cases hu; subst huv'; exact ⟨hv'_m, hw'_m⟩
      · cases hu; subst huw'; exact ⟨hw'_m, hv'_m⟩
      · push Not at huvw
        exact ⟨mem_erase.mpr ⟨huvw.2, mem_erase.mpr ⟨huvw.1, (Γ.aEdge_mem hu).1⟩⟩,
          mem_erase.mpr ⟨aEdge_ne haw hu huw',
            mem_erase.mpr ⟨aEdge_ne hav hu huv', (Γ.aEdge_mem hu).2⟩⟩⟩,
    fun {u z} hu ↦ by
      dsimp only [a'] at hu ⊢; split_ifs at hu with huvw huv' huw'
      · cases hu; subst huv'; simp [hvw'.symm, hww'.symm, hv'w'.symm]
      · cases hu; subst huw'; simp [hvv'.symm, hwv'.symm]
      · push Not at huvw; simp [aEdge_ne hav hu huv', aEdge_ne haw hu huw',
          aEdge_ne hav' hu huvw.1, aEdge_ne haw' hu huvw.2, Γ.aEdge_symm hu],
    hok.1, hok.2.1, hok.2.2.1,
    conn_bypass Γ.aEdge_symm Γ.connected ((erase_subset w _).trans (erase_subset v Γ.verts))
      (fun {x y} hx hy hadj ↦ by
        have hxw := (mem_erase.mp hx).1; have hxv := (mem_erase.mp (mem_erase.mp hx).2).1
        have hyw := (mem_erase.mp hy).1; have hyv := (mem_erase.mp (mem_erase.mp hy).2).1
        rw [natAdj_iff] at hadj; rcases hadj with ha | hb | hb
        · exact rtg_a (by simp [a', hxv, hxw,
            show x ≠ v' from fun h ↦ hyv (Option.some.inj (hav'.symm.trans (h ▸ ha))).symm,
            show x ≠ w' from fun h ↦ hyw (Option.some.inj (haw'.symm.trans (h ▸ ha))).symm, ha])
        · exact rtg_b (by simp [b', hxv, hxw, hb])
        · exact rtg_bi (by simp [b', hyv, hyw, hb]))
      (fun {x y} hx hy ⟨z₁, hz₁, hxz₁⟩ ⟨z₂, hz₂, hyz₂⟩ ↦ by
        have hpair : ∀ {t z}, t ∈ V' → z ∉ V' → NatAdj Γ.aEdge Γ.bEdge t z → t = v' ∨ t = w' := by
          intro t z ht hz htz
          have htw := (mem_erase.mp ht).1; have htv := (mem_erase.mp (mem_erase.mp ht).2).1
          rw [natAdj_iff] at htz; rcases htz with ha | hb | hb
          · rcases eq_ne2 hz (Γ.aEdge_mem ha).2 with rfl | rfl
            · exact Or.inl (Option.some.inj (hav.symm.trans (Γ.aEdge_symm ha))).symm
            · exact Or.inr (Option.some.inj (haw.symm.trans (Γ.aEdge_symm ha))).symm
          · rcases eq_ne2 hz (Γ.bEdge_mem hb).2 with rfl | rfl
            exacts [absurd rfl (hbI hb ⟨htv, htw⟩).1, absurd rfl (hbI hb ⟨htv, htw⟩).2]
          · rcases hbO hb (eq_ne2 hz (Γ.bEdge_mem hb).1) with rfl | rfl
            exacts [absurd rfl htv, absurd rfl htw]
        rcases hpair hx hz₁ hxz₁ with rfl | rfl <;> rcases hpair hy hz₂ hyz₂ with rfl | rfl
        · exact .refl
        · exact rtg_a (by simp [a', hvv'.symm, hwv'.symm])
        · exact rtg_a (by simp [a', hvw'.symm, hww'.symm, hv'w'.symm])
        · exact .refl),
    fun u hu ↦ by
      have huw := (mem_erase.mp hu).1; have huv := (mem_erase.mp (mem_erase.mp hu).2).1
      dsimp only [a']; by_cases huv' : u = v'; · subst huv'; simp [hvv'.symm, hwv'.symm]
      · by_cases huw' : u = w'; · subst huw'; simp [hvw'.symm, hww'.symm, hv'w'.symm]
        · simp [huv, huw, huv', huw', Γ.hasA u (mem_of_mem_erase (mem_of_mem_erase hu))],
    hok.2.2.2⟩

@[simp] theorem applyKappa3_verts (Γ : WeakLabeledGraph) (v w v' w' : ℕ)
    (h : CanKappa3 Γ v w v' w') :
    (applyKappa3 Γ v w v' w' h).verts = (Γ.verts.erase v).erase w := by rfl
@[simp] theorem applyKappa3_aEdge (Γ : WeakLabeledGraph) (v w v' w' : ℕ)
    (h : CanKappa3 Γ v w v' w') (u : ℕ) : (applyKappa3 Γ v w v' w' h).aEdge u =
      if u = v ∨ u = w then none else if u = v' then some w'
      else if u = w' then some v' else Γ.aEdge u := by rfl
@[simp] theorem applyKappa3_bEdge (Γ : WeakLabeledGraph) (v w v' w' : ℕ)
    (h : CanKappa3 Γ v w v' w') (u : ℕ) :
    (applyKappa3 Γ v w v' w' h).bEdge u = if u = v ∨ u = w then none else Γ.bEdge u := by rfl

theorem applyKappa3_combType (Γ : WeakLabeledGraph) (v w v' w' : ℕ) (h : CanKappa3 Γ v w v' w') :
    (applyKappa3 Γ v w v' w' h).combType = tauAddKappa3 Γ.combType := by
  classical
  have ⟨hv, hw, hv', hw', hvw, hvv', hvw', hwv', hww', hv'w', hbv, hbw, hav, haw⟩ := h
  have hav' := Γ.aEdge_symm hav; have haw' := Γ.aEdge_symm haw; set Δ := applyKappa3 Γ v w v' w' h
  have hn : Δ.verts.card = Γ.verts.card - 2 := by
    rw [applyKappa3_verts, card_erase_of_mem (mem_erase.mpr ⟨hvw.symm, hw⟩), card_erase_of_mem hv]
    omega
  have hl2 : Δ.combType.l₂ = Γ.combType.l₂ := by
    rw [combType_l₂, combType_l₂]; refine fcard_eq fun u ↦ ?_
    simp only [Δ, applyKappa3_verts, applyKappa3_aEdge, mem_erase]
    by_cases huv : u = v; · subst huv; simp [hav, hvv'.symm]
    · by_cases huw : u = w; · subst huw; simp [haw, hww'.symm]
      · by_cases huv' : u = v'; · subst huv'; simp [huv, huw, hav', hvv', hv'w'.symm]
        · by_cases huw' : u = w'; · subst huw'; simp [huv, huw, huv', haw', hww', hv'w']
          · simp [huv, huw, huv', huw']
  have ⟨hl3, hk3⟩ :=
    erase2_isoB_bCounts (Δ := Δ) hv hvw hbv hbw (Or.inl ⟨rfl, rfl⟩) rfl (fun _ ↦ rfl)
  have h1 := Γ.two_mul_k₂_add_l₂; have h2 := Δ.two_mul_k₂_add_l₂
  have h4 := card4 hv hw hv' hw' hvw hvv' hvw' hwv' hww' hv'w'
  ext <;> simp only [tauAddKappa3, combType_n] <;> omega

/-- Every isolated $b$-edge $v \xrightarrow{b} w$ in a graph with $n \ge 4$ and $\ell_2 = 0$
admits a unique $(\kappa_3, v \to w, v', w')$-move. -/
theorem canKappa3_of_isolatedB {Γ : WeakLabeledGraph} (hn : 4 ≤ Γ.verts.card)
    (hl₂ : Γ.combType.l₂ = 0) {v w : ℕ} (hv : v ∈ Γ.verts) (hw : w ∈ Γ.verts) (hvw : v ≠ w)
    (hbv : Γ.bEdge v = some w) (hbw : Γ.bEdge w = none) : ∃ v' w', CanKappa3 Γ v w v' w' := by
  have hno : ∀ u ∈ Γ.verts, Γ.aEdge u ≠ some u := fun u hu hau ↦ by
    rw [combType_l₂, card_eq_zero] at hl₂
    have hm : u ∈ Γ.verts.filter (fun x ↦ Γ.aEdge x = some x) := mem_filter.mpr ⟨hu, hau⟩
    rw [hl₂] at hm; simp at hm
  have hav_is := Γ.hasA v hv; have haw_is := Γ.hasA w hw
  cases hav : Γ.aEdge v with
  | none => rw [hav] at hav_is; simp at hav_is
  | some v' =>
    cases haw : Γ.aEdge w with
    | none => rw [haw] at haw_is; simp at haw_is
    | some w' =>
      have hvv' : v ≠ v' := fun h ↦ hno v hv (h ▸ hav)
      have hww' : w ≠ w' := fun h ↦ hno w hw (h ▸ haw)
      have hwv' : w ≠ v' := fun h ↦ by
        subst h; have hawv := Γ.aEdge_symm hav
        have hex : ∃ y ∈ Γ.verts, y ∉ ({v, w} : Finset ℕ) := by
          by_contra hall; push Not at hall
          have hc := card_le_card (show Γ.verts ⊆ {v, w} from fun y hy ↦ hall y hy)
          rw [card_pair hvw] at hc; omega
        rcases hex with ⟨y₀, hy₀V, hy₀⟩
        rcases exists_adj_out Γ (mem_insert_self v {w}) hv hy₀V hy₀ with ⟨x, hx, y, _, hy, hxy⟩
        simp only [mem_insert, mem_singleton] at hx hy; push Not at hy
        rw [natAdj_iff] at hxy; rcases hx with rfl | rfl
        · rcases hxy with ha | hb | hb
          · exact hy.2 (Option.some.inj (hav.symm.trans ha)).symm
          · exact hy.2 (Option.some.inj (hbv.symm.trans hb)).symm
          · exact isoB_no_in Γ hbv hbw y hb
        · rcases hxy with ha | hb | hb
          · exact hy.1 (Option.some.inj (hawv.symm.trans ha)).symm
          · rw [hbw] at hb; simp at hb
          · exact hy.1 (Γ.bEdge_inj hb hbv)
      have hvw' : v ≠ w' := fun h ↦
        hwv' (Option.some.inj ((Γ.aEdge_symm (h ▸ haw)).symm.trans hav))
      have hv'w' : v' ≠ w' := fun h ↦
        hvw (Option.some.inj ((Γ.aEdge_symm hav).symm.trans (Γ.aEdge_symm (h ▸ haw))))
      exact ⟨v', w', hv, hw, (Γ.aEdge_mem hav).2, (Γ.aEdge_mem haw).2,
        hvw, hvv', hvw', hwv', hww', hv'w', hbv, hbw, hav, haw⟩

/-! ### Three Exceptional Moves -/

/-- The three exceptional moves on weakly labeled graphs (Section 3.1). -/
inductive ExceptionalMove : WeakLabeledGraph → WeakLabeledGraph → Prop
  | delta1 {Γ : WeakLabeledGraph} (hτ : Γ.combType = ⟨1, 0, 0, 1, 1⟩) (hne : Γ.verts ≠ {1}) :
      ExceptionalMove Γ delta1
  | delta3 {Γ : WeakLabeledGraph} (hτ : Γ.combType = ⟨2, 0, 1, 2, 0⟩) :
      ExceptionalMove Γ delta1
  | delta2 {Γ : WeakLabeledGraph} (hτ : Γ.combType = ⟨2, 1, 1, 0, 0⟩) (hne : Γ ≠ delta2) :
      ExceptionalMove Γ delta2

theorem exceptionalMove_iff (Γ Δ : WeakLabeledGraph) :
    ExceptionalMove Γ Δ ↔
      (Γ.combType = ⟨1, 0, 0, 1, 1⟩ ∧ Γ.verts ≠ {1} ∧ Δ = delta1) ∨
      (Γ.combType = ⟨2, 0, 1, 2, 0⟩ ∧ Δ = delta1) ∨
      (Γ.combType = ⟨2, 1, 1, 0, 0⟩ ∧ Γ ≠ delta2 ∧ Δ = delta2) :=
  ⟨by rintro (⟨hτ, hne⟩ | ⟨hτ⟩ | ⟨hτ, hne⟩)
      exacts [Or.inl ⟨hτ, hne, rfl⟩, Or.inr (Or.inl ⟨hτ, rfl⟩), Or.inr (Or.inr ⟨hτ, hne, rfl⟩)],
   by rintro (⟨hτ, hne, rfl⟩ | ⟨hτ, rfl⟩ | ⟨hτ, hne, rfl⟩)
      exacts [.delta1 hτ hne, .delta3 hτ, .delta2 hτ hne]⟩

end

end Papers.arxiv_2310_18923
