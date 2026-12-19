import Target

private abbrev f0a9MkTL (n : ℕ) (ν : ℂ) :
    FreeAlgebra ℂ (Fin (n - 1)) →ₐ[ℂ] FloresPeltolaValenced.TL n ν :=
  RingQuot.mkAlgHom ℂ (FloresPeltolaValenced.tlRel n ν)

private noncomputable def f0a9GTL (n : ℕ) (ν : ℂ) (i : Fin (n - 1)) :
    FloresPeltolaValenced.TL n ν :=
  f0a9MkTL n ν (FreeAlgebra.ι ℂ i)

private lemma f0a9GTL_sq (n : ℕ) (ν : ℂ) (i : Fin (n - 1)) :
    f0a9GTL n ν i * f0a9GTL n ν i = ν • f0a9GTL n ν i := by
  have hrel : FloresPeltolaValenced.tlRel n ν
      (FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ i) (ν • FreeAlgebra.ι ℂ i) :=
    Or.inl ⟨i, rfl, rfl⟩
  have h := RingQuot.mkAlgHom_rel ℂ hrel
  simpa [f0a9GTL, f0a9MkTL, map_mul, map_smul] using h

private lemma f0a9GTL_aba (n : ℕ) (ν : ℂ) (i j : Fin (n - 1))
    (hij : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    f0a9GTL n ν i * f0a9GTL n ν j * f0a9GTL n ν i = f0a9GTL n ν i := by
  have hrel : FloresPeltolaValenced.tlRel n ν
      (FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ i) (FreeAlgebra.ι ℂ i) :=
    Or.inr (Or.inl ⟨i, j, hij, rfl, rfl⟩)
  have h := RingQuot.mkAlgHom_rel ℂ hrel
  simpa [f0a9GTL, f0a9MkTL, map_mul] using h

private lemma f0a9GTL_comm (n : ℕ) (ν : ℂ) (i j : Fin (n - 1))
    (hij : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    f0a9GTL n ν i * f0a9GTL n ν j = f0a9GTL n ν j * f0a9GTL n ν i := by
  have hrel : FloresPeltolaValenced.tlRel n ν
      (FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j) (FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ i) :=
    Or.inr (Or.inr ⟨i, j, hij, rfl, rfl⟩)
  have h := RingQuot.mkAlgHom_rel ℂ hrel
  simpa [f0a9GTL, f0a9MkTL, map_mul] using h

private noncomputable def f0a9SpanSet (n : ℕ) (ν : ℂ) : ℕ → Set (FloresPeltolaValenced.TL n ν)
  | 0 => {1}
  | m + 1 =>
    if hm : m < n - 1 then
      f0a9SpanSet n ν m ∪
        (fun p : FloresPeltolaValenced.TL n ν × FloresPeltolaValenced.TL n ν =>
          p.1 * f0a9GTL n ν ⟨m, hm⟩ * p.2) '' (f0a9SpanSet n ν m ×ˢ f0a9SpanSet n ν m)
    else f0a9SpanSet n ν m

private lemma f0a9SpanSet_finite (n : ℕ) (ν : ℂ) (m : ℕ) : (f0a9SpanSet n ν m).Finite := by
  induction m with
  | zero => exact Set.finite_singleton 1
  | succ m ih =>
    simp only [f0a9SpanSet]
    split_ifs with hm
    · exact ih.union ((ih.prod ih).image _)
    · exact ih

private noncomputable def f0a9Sub (n : ℕ) (ν : ℂ) (m : ℕ) :
    Submodule ℂ (FloresPeltolaValenced.TL n ν) :=
  Submodule.span ℂ (f0a9SpanSet n ν m)

private lemma f0a9Sub_mono (n : ℕ) (ν : ℂ) (m : ℕ) :
    f0a9Sub n ν m ≤ f0a9Sub n ν (m + 1) := by
  apply Submodule.span_mono
  intro x hx
  simp only [f0a9SpanSet]
  split_ifs with hm
  · exact Or.inl hx
  · exact hx

private lemma f0a9Sub_props (n : ℕ) (ν : ℂ) (m : ℕ) :
    m ≤ n - 1 →
    (1 : FloresPeltolaValenced.TL n ν) ∈ f0a9Sub n ν m ∧
    (∀ i : Fin (n - 1), i.val < m → f0a9GTL n ν i ∈ f0a9Sub n ν m) ∧
    (∀ x ∈ f0a9Sub n ν m, ∀ y ∈ f0a9Sub n ν m, x * y ∈ f0a9Sub n ν m) ∧
    (∀ j : Fin (n - 1), m < j.val → ∀ x ∈ f0a9Sub n ν m,
      f0a9GTL n ν j * x = x * f0a9GTL n ν j) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm_le
    cases m with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact Submodule.subset_span (by simp [f0a9SpanSet])
      · intro i hi; omega
      · intro x hx y hy
        rw [f0a9Sub, f0a9SpanSet] at hx hy ⊢
        simp only [Submodule.mem_span_singleton] at hx hy ⊢
        rcases hx with ⟨a, rfl⟩
        rcases hy with ⟨b, rfl⟩
        exact ⟨a * b, by rw [smul_mul_assoc, mul_smul_comm, mul_one, mul_smul]⟩
      · intro j _ x hx
        rw [f0a9Sub, f0a9SpanSet] at hx
        simp only [Submodule.mem_span_singleton] at hx
        rcases hx with ⟨a, rfl⟩
        rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    | succ m =>
      have hm : m < n - 1 := by omega
      rcases ih m (Nat.lt_succ_self m) (by omega) with ⟨h1, hg, hmul, hcomm⟩
      let u := f0a9GTL n ν ⟨m, hm⟩
      let K : Submodule ℂ (FloresPeltolaValenced.TL n ν) :=
        Submodule.span ℂ
          ((fun p : FloresPeltolaValenced.TL n ν × FloresPeltolaValenced.TL n ν =>
            p.1 * u * p.2) '' (f0a9SpanSet n ν m ×ˢ f0a9SpanSet n ν m))
      have hK_le : K ≤ f0a9Sub n ν (m + 1) := by
        apply Submodule.span_mono
        intro x hx
        simp only [f0a9SpanSet, hm, ↓reduceDIte]
        exact Or.inr hx
      have hMm_le : f0a9Sub n ν m ≤ f0a9Sub n ν (m + 1) := f0a9Sub_mono n ν m
      have h_au_b : ∀ a ∈ f0a9Sub n ν m, ∀ b ∈ f0a9Sub n ν m, a * u * b ∈ K := by
        intro a ha b hb
        refine Submodule.span_induction (p := fun a _ => a * u * b ∈ K) ?_ ?_ ?_ ?_ ha
        · intro a0 ha0
          refine Submodule.span_induction (p := fun b _ => a0 * u * b ∈ K) ?_ ?_ ?_ ?_ hb
          · intro b0 hb0
            apply Submodule.subset_span
            exact ⟨(a0, b0), ⟨ha0, hb0⟩, rfl⟩
          · simp
          · intro x y _ _ hx hy; rw [mul_add]; exact K.add_mem hx hy
          · intro c x _ hx; rw [mul_smul_comm]; exact K.smul_mem c hx
        · simp
        · intro x y _ _ hx hy; rw [add_mul, add_mul]; exact K.add_mem hx hy
        · intro c x _ hx; rw [smul_mul_assoc, smul_mul_assoc]; exact K.smul_mem c hx
      have hK_mul_left : ∀ a ∈ f0a9Sub n ν m, ∀ z ∈ K, a * z ∈ K := by
        intro a ha z hz
        refine Submodule.span_induction (p := fun z _ => a * z ∈ K) ?_ ?_ ?_ ?_ hz
        · intro z0 hz0
          rcases hz0 with ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
          have h1' : a * (p * u * q) = (a * p) * u * q := by noncomm_ring
          rw [h1']
          exact h_au_b (a * p) (hmul a ha p (Submodule.subset_span hp)) q (Submodule.subset_span hq)
        · simp
        · intro x y _ _ hx hy; rw [mul_add]; exact K.add_mem hx hy
        · intro c x _ hx; rw [mul_smul_comm]; exact K.smul_mem c hx
      have hK_mul_right : ∀ z ∈ K, ∀ b ∈ f0a9Sub n ν m, z * b ∈ K := by
        intro z hz b hb
        refine Submodule.span_induction (p := fun z _ => z * b ∈ K) ?_ ?_ ?_ ?_ hz
        · intro z0 hz0
          rcases hz0 with ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
          have h1' : p * u * q * b = p * u * (q * b) := by noncomm_ring
          rw [h1']
          exact h_au_b p (Submodule.subset_span hp) (q * b) (hmul q (Submodule.subset_span hq) b hb)
        · simp
        · intro x y _ _ hx hy; rw [add_mul]; exact K.add_mem hx hy
        · intro c x _ hx; rw [smul_mul_assoc]; exact K.smul_mem c hx
      have h_uzu : ∀ z ∈ f0a9Sub n ν m, u * z * u ∈ K := by
        intro z hz
        refine Submodule.span_induction (p := fun z _ => u * z * u ∈ K) ?_ ?_ ?_ ?_ hz
        · intro z0 hz0
          cases m with
          | zero =>
            simp only [f0a9SpanSet, Set.mem_singleton_iff] at hz0
            subst hz0
            have : u * 1 * u = ν • (1 * u * 1) := by
              simp [u, f0a9GTL_sq]
            rw [this]
            exact K.smul_mem ν (h_au_b 1 h1 1 h1)
          | succ m' =>
            have hm' : m' < n - 1 := by omega
            simp only [f0a9SpanSet, hm', ↓reduceDIte, Set.mem_union] at hz0
            have hcomm_m' : ∀ x ∈ f0a9Sub n ν m', u * x = x * u :=
              (ih m' (by omega) (by omega)).2.2.2 ⟨m' + 1, hm⟩ (by dsimp; omega)
            rcases hz0 with hz0 | hz0
            · have hz0_mem : z0 ∈ f0a9Sub n ν m' := Submodule.subset_span hz0
              have hcz : u * z0 = z0 * u := hcomm_m' z0 hz0_mem
              have : u * z0 * u = ν • (z0 * u * 1) := by
                rw [hcz, mul_assoc, f0a9GTL_sq, mul_one, mul_smul_comm]
              rw [this]
              exact K.smul_mem ν (h_au_b z0 (f0a9Sub_mono n ν m' hz0_mem) 1 h1)
            · rcases hz0 with ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
              have hp_mem : p ∈ f0a9Sub n ν m' := Submodule.subset_span hp
              have hq_mem : q ∈ f0a9Sub n ν m' := Submodule.subset_span hq
              have hcp : u * p = p * u := hcomm_m' p hp_mem
              have hcq : u * q = q * u := hcomm_m' q hq_mem
              have haba : u * f0a9GTL n ν ⟨m', hm'⟩ * u = u :=
                f0a9GTL_aba n ν ⟨m' + 1, hm⟩ ⟨m', hm'⟩ (Or.inr rfl)
              have : u * (p * f0a9GTL n ν ⟨m', hm'⟩ * q) * u = p * u * q := by
                calc u * (p * f0a9GTL n ν ⟨m', hm'⟩ * q) * u
                    = (u * p) * f0a9GTL n ν ⟨m', hm'⟩ * (q * u) := by noncomm_ring
                  _ = (p * u) * f0a9GTL n ν ⟨m', hm'⟩ * (u * q) := by rw [hcp, hcq]
                  _ = p * (u * f0a9GTL n ν ⟨m', hm'⟩ * u) * q := by noncomm_ring
                  _ = p * u * q := by rw [haba]
              rw [this]
              exact h_au_b p (f0a9Sub_mono n ν m' hp_mem) q (f0a9Sub_mono n ν m' hq_mem)
        · simp
        · intro x y _ _ hx hy; rw [mul_add, add_mul]; exact K.add_mem hx hy
        · intro c x _ hx; rw [mul_smul_comm, smul_mul_assoc]; exact K.smul_mem c hx
      have hK_mul_K : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K := by
        intro x hx y hy
        refine Submodule.span_induction (p := fun x _ => x * y ∈ K) ?_ ?_ ?_ ?_ hx
        · intro x0 hx0
          rcases hx0 with ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
          refine Submodule.span_induction (p := fun y _ => a * u * b * y ∈ K) ?_ ?_ ?_ ?_ hy
          · intro y0 hy0
            rcases hy0 with ⟨⟨c, d⟩, ⟨hc, hd⟩, rfl⟩
            have hbc : b * c ∈ f0a9Sub n ν m :=
              hmul b (Submodule.subset_span hb) c (Submodule.subset_span hc)
            have hmid : u * (b * c) * u ∈ K := h_uzu (b * c) hbc
            have heq : a * u * b * (c * u * d) = a * (u * (b * c) * u) * d := by noncomm_ring
            rw [heq]
            exact hK_mul_right _ (hK_mul_left a (Submodule.subset_span ha) _ hmid) d
              (Submodule.subset_span hd)
          · simp
          · intro z1 z2 _ _ hz1 hz2; rw [mul_add]; exact K.add_mem hz1 hz2
          · intro c z _ hz; rw [mul_smul_comm]; exact K.smul_mem c hz
        · simp
        · intro z1 z2 _ _ hz1 hz2; rw [add_mul]; exact K.add_mem hz1 hz2
        · intro c z _ hz; rw [smul_mul_assoc]; exact K.smul_mem c hz
      have hsub_eq : f0a9Sub n ν (m + 1) = f0a9Sub n ν m ⊔ K := by
        simp only [f0a9Sub, f0a9SpanSet, hm, ↓reduceDIte, Submodule.span_union, K, u]
      refine ⟨hMm_le h1, ?_, ?_, ?_⟩
      · intro i hi
        by_cases him : i.val < m
        · exact hMm_le (hg i him)
        · have hieq : i = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
          rw [hieq]
          have : f0a9GTL n ν ⟨m, hm⟩ = 1 * u * 1 := by simp [u]
          rw [this]
          exact hK_le (h_au_b 1 h1 1 h1)
      · intro x hx y hy
        rw [hsub_eq] at hx hy ⊢
        rcases Submodule.mem_sup.mp hx with ⟨x1, hx1, x2, hx2, rfl⟩
        rcases Submodule.mem_sup.mp hy with ⟨y1, hy1, y2, hy2, rfl⟩
        have heq : (x1 + x2) * (y1 + y2) =
            x1 * y1 + (x1 * y2 + x2 * y1 + x2 * y2) := by noncomm_ring
        rw [heq]
        exact Submodule.mem_sup.mpr ⟨x1 * y1, hmul x1 hx1 y1 hy1,
          x1 * y2 + x2 * y1 + x2 * y2,
          K.add_mem (K.add_mem (hK_mul_left x1 hx1 y2 hy2) (hK_mul_right x2 hx2 y1 hy1))
            (hK_mul_K x2 hx2 y2 hy2),
          rfl⟩
      · intro j hj x hx
        rw [hsub_eq] at hx
        rcases Submodule.mem_sup.mp hx with ⟨x1, hx1, x2, hx2, rfl⟩
        rw [mul_add, add_mul, hcomm j (by omega) x1 hx1]
        congr 1
        refine Submodule.span_induction
          (p := fun x2 _ => f0a9GTL n ν j * x2 = x2 * f0a9GTL n ν j) ?_ ?_ ?_ ?_ hx2
        · intro z0 hz0
          rcases hz0 with ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
          have hcp := hcomm j (by omega) p (Submodule.subset_span hp)
          have hcq := hcomm j (by omega) q (Submodule.subset_span hq)
          have hcu : f0a9GTL n ν j * u = u * f0a9GTL n ν j :=
            f0a9GTL_comm n ν j ⟨m, hm⟩ (Or.inr (by dsimp; omega))
          calc f0a9GTL n ν j * (p * u * q)
              = (f0a9GTL n ν j * p) * u * q := by noncomm_ring
            _ = (p * f0a9GTL n ν j) * u * q := by rw [hcp]
            _ = p * (f0a9GTL n ν j * u) * q := by noncomm_ring
            _ = p * (u * f0a9GTL n ν j) * q := by rw [hcu]
            _ = p * u * (f0a9GTL n ν j * q) := by noncomm_ring
            _ = p * u * (q * f0a9GTL n ν j) := by rw [hcq]
            _ = p * u * q * f0a9GTL n ν j := by noncomm_ring
        · simp
        · intro a b _ _ ha hb; rw [mul_add, add_mul, ha, hb]
        · intro c a _ ha; rw [mul_smul_comm, smul_mul_assoc, ha]

private lemma f0a9_tl_module_finite (n : ℕ) (ν : ℂ) :
    Module.Finite ℂ (FloresPeltolaValenced.TL n ν) := by
  rcases f0a9Sub_props n ν (n - 1) le_rfl with ⟨h1, hg, hmul, _⟩
  have hmem : ∀ x : FloresPeltolaValenced.TL n ν, x ∈ f0a9Sub n ν (n - 1) := by
    intro x
    obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (FloresPeltolaValenced.tlRel n ν) x
    induction w using FreeAlgebra.induction with
    | grade0 r =>
      have : f0a9MkTL n ν (algebraMap ℂ _ r) = r • (1 : FloresPeltolaValenced.TL n ν) := by
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      rw [this]
      exact (f0a9Sub n ν (n - 1)).smul_mem r h1
    | grade1 i =>
      exact hg i i.isLt
    | add a b ha hb =>
      rw [map_add]
      exact (f0a9Sub n ν (n - 1)).add_mem ha hb
    | mul a b ha hb =>
      rw [map_mul]
      exact hmul _ ha _ hb
  have htop : f0a9Sub n ν (n - 1) = ⊤ := eq_top_iff.mpr fun x _ => hmem x
  rw [Module.finite_def, ← htop]
  exact Submodule.fg_span (f0a9SpanSet_finite n ν (n - 1))

private abbrev f0a9KEx : Fin 2 → ℕ := fun _ => 2
private abbrev f0a9SigmaEx : List ℕ := FloresPeltolaValenced.sizes 1 f0a9KEx

private lemma f0a9SigmaEx_eq : f0a9SigmaEx = [2, 1, 1, 2] := by
  decide

private lemma f0a9Qint_one (m : ℕ) : FloresPeltolaValenced.qint (1 : ℂ) m = (m : ℂ) := by
  simp [FloresPeltolaValenced.qint]

private noncomputable def f0a9U0 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![(-3 / 2 : ℂ), -3 / 2, 0, 0]

private noncomputable def f0a9U2 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![(-3 / 2 : ℂ), 0, -3 / 2, 0]

private noncomputable def f0a9U1 (t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun (_ : Fin 4) (j : Fin 4) => ![t, -2 / 3 - t, -2 / 3 - t, -2 / 3 + t] j

private lemma f0a9U0_sq : f0a9U0 * f0a9U0 = (-3 / 2 : ℂ) • f0a9U0 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [f0a9U0, Matrix.mul_apply, Fin.sum_univ_four]

private lemma f0a9U2_sq : f0a9U2 * f0a9U2 = (-3 / 2 : ℂ) • f0a9U2 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [f0a9U2, Matrix.mul_apply, Fin.sum_univ_four]

private lemma f0a9U1_sq (t : ℂ) : f0a9U1 t * f0a9U1 t = (-2 : ℂ) • f0a9U1 t := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [f0a9U1, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma f0a9U0_U2_comm : f0a9U0 * f0a9U2 = f0a9U2 * f0a9U0 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [f0a9U0, f0a9U2, Matrix.mul_apply, Fin.sum_univ_four]

private lemma f0a9U1_U0_U1 (t : ℂ) : f0a9U1 t * f0a9U0 * f0a9U1 t = f0a9U1 t := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [f0a9U0, f0a9U1, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma f0a9U1_U2_U1 (t : ℂ) : f0a9U1 t * f0a9U2 * f0a9U1 t = f0a9U1 t := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [f0a9U2, f0a9U1, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma f0a9U1_U0_U2_U1 (t : ℂ) :
    f0a9U1 t * f0a9U0 * f0a9U2 * f0a9U1 t = ((9 / 4 : ℂ) * t) • f0a9U1 t := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [f0a9U0, f0a9U1, f0a9U2, Matrix.mul_apply, Fin.sum_univ_four, smul_eq_mul] <;>
    (left; ring)

private noncomputable def f0a9GenMat (t : ℂ) :
    Fin (f0a9SigmaEx.length - 1) → Matrix (Fin 4) (Fin 4) ℂ :=
  fun i =>
    match i.val with
    | 0 => f0a9U0
    | 1 => f0a9U1 t
    | _ => f0a9U2

private noncomputable def f0a9RepAlgHom (t : ℂ) :
    FloresPeltolaValenced.Presentation 1 f0a9SigmaEx →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  RingQuot.liftAlgHom ℂ
    ⟨FreeAlgebra.lift ℂ (f0a9GenMat t), by
      intro x y hrel
      rcases hrel with
        ⟨i, j, hij, hsi, hsi1, rfl, rfl⟩ |
        ⟨i, j, hij, hsi, hsj1, rfl, rfl⟩ |
        ⟨i, rfl, rfl⟩ |
        ⟨i, j, hij, rfl, rfl⟩
      · have hlen : f0a9SigmaEx.length - 1 = 3 := by rw [f0a9SigmaEx_eq]; rfl
        have hi : i.val < 3 := hlen ▸ i.isLt
        have hj : j.val < 3 := hlen ▸ j.isLt
        have hsi' : ([2, 1, 1, 2] : List ℕ)[i.val]?.getD 0 = 1 := by
          simpa [f0a9SigmaEx_eq] using hsi
        have hsi1' : ([2, 1, 1, 2] : List ℕ)[i.val + 1]?.getD 0 = 1 := by
          simpa [f0a9SigmaEx_eq] using hsi1
        have hi1 : i.val = 1 := by
          interval_cases hv : i.val
          · simp at hsi'
          · rfl
          · simp at hsi1'
        have hj02 : j.val = 0 ∨ j.val = 2 := by omega
        rcases hj02 with hj0 | hj2
        · simp [map_mul, FreeAlgebra.lift_ι_apply, f0a9GenMat, hi1, hj0, f0a9U1_U0_U1]
        · simp [map_mul, FreeAlgebra.lift_ι_apply, f0a9GenMat, hi1, hj2, f0a9U1_U2_U1]
      · have hlen : f0a9SigmaEx.length - 1 = 3 := by rw [f0a9SigmaEx_eq]; rfl
        have hi : i.val < 3 := hlen ▸ i.isLt
        have hj : j.val < 3 := hlen ▸ j.isLt
        have hsi' : ([2, 1, 1, 2] : List ℕ)[i.val]?.getD 0 = 1 := by
          simpa [f0a9SigmaEx_eq] using hsi
        have hsj1' : ([2, 1, 1, 2] : List ℕ)[j.val + 1]?.getD 0 = 1 := by
          simpa [f0a9SigmaEx_eq] using hsj1
        interval_cases hv : i.val
        · simp at hsi'
        · have hj2 : j.val = 2 := by omega
          rw [hj2] at hsj1'; simp at hsj1'
        · omega
      · have hlen : f0a9SigmaEx.length - 1 = 3 := by rw [f0a9SigmaEx_eq]; rfl
        have hi : i.val < 3 := hlen ▸ i.isLt
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, f0a9GenMat]
        interval_cases hv : i.val
        · have hr : max (f0a9SigmaEx[0]?.getD 0) (f0a9SigmaEx[1]?.getD 0) = 2 := by
            rw [f0a9SigmaEx_eq]; rfl
          simp only [hr, f0a9Qint_one, Nat.cast_ofNat]
          simpa [neg_div] using f0a9U0_sq
        · have hr : max (f0a9SigmaEx[1]?.getD 0) (f0a9SigmaEx[2]?.getD 0) = 1 := by
            rw [f0a9SigmaEx_eq]; rfl
          simp only [hr, f0a9Qint_one, Nat.cast_one, div_one]
          exact f0a9U1_sq t
        · have hr : max (f0a9SigmaEx[2]?.getD 0) (f0a9SigmaEx[3]?.getD 0) = 2 := by
            rw [f0a9SigmaEx_eq]; rfl
          simp only [hr, f0a9Qint_one, Nat.cast_ofNat]
          simpa [neg_div] using f0a9U2_sq
      · have hlen : f0a9SigmaEx.length - 1 = 3 := by rw [f0a9SigmaEx_eq]; rfl
        have hi : i.val < 3 := hlen ▸ i.isLt
        have hj : j.val < 3 := hlen ▸ j.isLt
        simp only [map_mul, FreeAlgebra.lift_ι_apply, f0a9GenMat]
        interval_cases hv : i.val <;> interval_cases jv : j.val <;> try omega
        · exact f0a9U0_U2_comm
        · exact f0a9U0_U2_comm.symm⟩

private noncomputable def f0a9UPres (idx : ℕ) (hidx : idx < f0a9SigmaEx.length - 1) :
    FloresPeltolaValenced.Presentation 1 f0a9SigmaEx :=
  RingQuot.mkAlgHom ℂ (FloresPeltolaValenced.valencedRel 1 f0a9SigmaEx)
    (FreeAlgebra.ι ℂ ⟨idx, hidx⟩)

private lemma f0a9SigmaEx_len : f0a9SigmaEx.length - 1 = 3 := by rw [f0a9SigmaEx_eq]; rfl

private noncomputable def f0a9XPres : FloresPeltolaValenced.Presentation 1 f0a9SigmaEx :=
  f0a9UPres 1 (by rw [f0a9SigmaEx_len]; omega) *
  f0a9UPres 0 (by rw [f0a9SigmaEx_len]; omega) *
  f0a9UPres 2 (by rw [f0a9SigmaEx_len]; omega) *
  f0a9UPres 1 (by rw [f0a9SigmaEx_len]; omega)

private lemma f0a9RepAlgHom_uPres (t : ℂ) (idx : ℕ) (hidx : idx < f0a9SigmaEx.length - 1) :
    f0a9RepAlgHom t (f0a9UPres idx hidx) = f0a9GenMat t ⟨idx, hidx⟩ := by
  simp [f0a9RepAlgHom, f0a9UPres, RingQuot.liftAlgHom_mkAlgHom_apply]

private lemma f0a9RepAlgHom_xPres_pow (t : ℂ) (k : ℕ) :
    f0a9RepAlgHom t (f0a9XPres ^ (k + 1)) =
      ((-2 : ℂ) ^ k * ((9 / 4 : ℂ) * t) ^ (k + 1)) • f0a9U1 t := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, pow_one, pow_zero, one_mul, f0a9XPres, map_mul,
      f0a9RepAlgHom_uPres, f0a9GenMat]
    exact f0a9U1_U0_U2_U1 t
  | succ k ih =>
    rw [pow_succ, map_mul, ih]
    have hx : f0a9RepAlgHom t f0a9XPres = ((9 / 4 : ℂ) * t) • f0a9U1 t := by
      simp only [f0a9XPres, map_mul, f0a9RepAlgHom_uPres, f0a9GenMat]
      exact f0a9U1_U0_U2_U1 t
    rw [hx, smul_mul_assoc, mul_smul_comm, f0a9U1_sq, smul_smul, smul_smul]
    congr 1
    ring

private lemma f0a9XPres_pow_linearIndependent (d : ℕ) :
    LinearIndependent ℂ (fun k : Fin (d + 1) => f0a9XPres ^ (k.val + 1)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let P : Polynomial ℂ :=
    Finset.sum Finset.univ fun k : Fin (d + 1) =>
      Polynomial.C (c k * (-2 : ℂ) ^ k.val * (9 / 4 : ℂ) ^ (k.val + 1)) *
        Polynomial.X ^ (k.val + 2)
  have hPeval : ∀ t : ℂ, P.eval t = 0 := by
    intro t
    have h0 :
        (f0a9RepAlgHom t (Finset.sum Finset.univ fun k : Fin (d + 1) =>
          c k • f0a9XPres ^ (k.val + 1))) 0 0 = 0 := by
      rw [hc, map_zero, Matrix.zero_apply]
    simp only [map_sum, map_smul, f0a9RepAlgHom_xPres_pow, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, f0a9U1, Matrix.of_apply, Matrix.cons_val_zero] at h0
    have hP : P.eval t =
        Finset.sum Finset.univ fun k : Fin (d + 1) =>
          c k * ((-2 : ℂ) ^ k.val * ((9 / 4 : ℂ) * t) ^ (k.val + 1) * t) := by
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow]
      have ht : t ^ (k.val + 2) = t ^ (k.val + 1) * t := by rw [pow_succ]
      rw [ht]
      ring
    rw [hP]
    simpa [mul_assoc] using h0
  have hPzero : P = 0 := by
    by_contra hne
    have hinf : Set.Infinite (Set.univ : Set ℂ) := Set.infinite_univ
    have hsub : (Set.univ : Set ℂ) ⊆ (P.roots.toFinset : Set ℂ) := by
      intro t _
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hne).mpr (hPeval t)))
    exact hinf ((Finset.finite_toSet _).subset hsub)
  intro k
  have hcoeff : P.coeff (k.val + 2) = 0 := by rw [hPzero, Polynomial.coeff_zero]
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
  rw [Finset.sum_eq_single k] at hcoeff
  · simp only [↓reduceIte, mul_one] at hcoeff
    have hnz : (-2 : ℂ) ^ k.val * (9 / 4 : ℂ) ^ (k.val + 1) ≠ 0 := by
      apply mul_ne_zero <;> exact pow_ne_zero _ (by norm_num)
    rw [mul_assoc] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_right hnz
  · intro j _ hjk
    have hne : k.val ≠ j.val := fun h => hjk (Fin.ext h.symm)
    simp [hne]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hspec := h 1 one_ne_zero 1 f0a9KEx (by
    intro i
    refine ⟨by norm_num [f0a9KEx], ?_⟩
    simp [FloresPeltolaValenced.pbar, f0a9KEx]
    exact WithTop.coe_lt_top 2)
  rcases hspec with ⟨f, _, hf_inj, _, _⟩
  have hfinTL : Module.Finite ℂ
      (FloresPeltolaValenced.TL (FloresPeltolaValenced.sizes 1 f0a9KEx).sum (-1 - 1⁻¹)) :=
    f0a9_tl_module_finite _ _
  have hfinPres : Module.Finite ℂ
      (FloresPeltolaValenced.Presentation 1 f0a9SigmaEx) :=
    Module.Finite.of_injective f hf_inj
  let d := Module.finrank ℂ (FloresPeltolaValenced.Presentation 1 f0a9SigmaEx)
  have hli := f0a9XPres_pow_linearIndependent d
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  omega
