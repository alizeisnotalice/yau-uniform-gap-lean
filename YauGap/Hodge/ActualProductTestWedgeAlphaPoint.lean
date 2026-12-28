module
public import YauGap.Hodge.ActualProductTestWedgeLipFull

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset ContinuousLinearMap
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators
namespace YauGap.Hodge
variable {n:ℕ} {ι J:Type*}[Fintype ι][Fintype J]
local notation "V" => LocalAmbient n

/-- Exact squared alternating form in the physical coordinate basis. -/
theorem actualProduct_coordinate_wedge_sq (u v:V):
    (1/2:ℝ)*(∑i:Fin (n+2),∑j:Fin (n+2),
      (⟪coordinateVector i,v⟫_ℝ*⟪u,coordinateVector j⟫_ℝ-
       ⟪coordinateVector j,v⟫_ℝ*⟪u,coordinateVector i⟫_ℝ)^2)=rootWedgeSquared u v:=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let U(i:Fin (n+2)):=⟪u,e i⟫_ℝ
  let Vv(i:Fin (n+2)):=⟪v,e i⟫_ℝ
  have hu:∑i,U i^2=‖u‖^2:=e.sum_sq_inner_left u
  have hv:∑i,Vv i^2=‖v‖^2:=e.sum_sq_inner_left v
  have huv:∑i,U i*Vv i=⟪u,v⟫_ℝ:=by
    calc
      _=∑i,⟪u,e i⟫_ℝ*⟪e i,v⟫_ℝ:=by apply sum_congr rfl;intro i _;unfold U Vv;rw[real_inner_comm (e i) v]
      _=_:=e.sum_inner_mul_inner u v
  have hrow(i:Fin (n+2)):
      (∑j,(Vv i*U j-Vv j*U i)^2)=Vv i^2*‖u‖^2+U i^2*‖v‖^2-2*(Vv i*U i)*⟪u,v⟫_ℝ:=by
    calc
      _=∑j,(Vv i^2*U j^2+U i^2*Vv j^2-2*(Vv i*U i)*(U j*Vv j)):=by
        apply sum_congr rfl;intro j _;ring
      _=_:=by rw[sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,hu,hv,huv]
  have hsum:∑i,(Vv i*U i)=⟪u,v⟫_ℝ:=by
    calc
      _=∑i,U i*Vv i:=by apply sum_congr rfl;intro i _;ring
      _=_:=huv
  unfold rootWedgeSquared
  change (1/2:ℝ)*(∑i,∑j,(⟪e i,v⟫_ℝ*U j-⟪e j,v⟫_ℝ*U i)^2)=_
  have hEv(i:Fin (n+2)):⟪e i,v⟫_ℝ=Vv i:=real_inner_comm _ _
  simp_rw[hEv,hrow]
  rw[sum_sub_distrib,sum_add_distrib,←sum_mul,←sum_mul,
    show (∑i,2*(Vv i*U i)*⟪u,v⟫_ℝ)=2*(∑i,Vv i*U i)*⟪u,v⟫_ℝ by rw[←sum_mul,←mul_sum],
    hv,hu,hsum]
  ring

theorem actualProduct_signed_overlap_square (g:ι→ℝ)(N:ℕ)
    (hN:((univ:Finset ι).filter (fun i=>g i≠0)).card≤N):
    (∑i,g i)^2≤(N:ℝ)*(∑i,g i^2):=by
  classical
  have hN':((univ:Finset ι).filter (fun i=>|g i|≠0)).card≤N:=by simpa only[abs_ne_zero] using hN
  have hS:=actualProduct_overlap_square (fun i=>|g i|) (fun i=>abs_nonneg _) N hN'
  have h:=pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs (s:=univ) g) 2
  rw[sq_abs] at h
  simpa only[sq_abs] using h.trans hS

theorem actualProduct_wedge_other_linear (u:V)(c:J→ℝ)(v:J→V){L:ℝ}(hL:0≤L)(hc:∀j,|c j|≤L):
    rootWedgeSquared u (∑j,c j•v j)≤(Fintype.card J:ℝ)*L^2*(∑j,rootWedgeSquared u (v j)):=by
  have hs(v:V):rootWedgeSquared u v=‖rootWedgeLinear u v‖^2:=by
    rw[root_wedge_linear_norm_sq]
    unfold rootWedgeSquared
    rw[real_inner_comm v u]
    ring
  simp_rw[hs,_root_.map_sum,map_smul]
  let g(j:J):ℝ:=‖c j•rootWedgeLinear u (v j)‖
  have hN:((univ:Finset J).filter (fun j=>g j≠0)).card≤Fintype.card J:=by
    simpa only[card_univ] using (card_filter_le (s:=univ) (fun j=>g j≠0))
  have h1:=pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (s:=univ) (fun j=>c j•rootWedgeLinear u (v j))) 2
  have h2:=actualProduct_overlap_square g (fun j=>norm_nonneg _) (Fintype.card J) hN
  have h3:∑j,g j^2≤L^2*∑j,‖rootWedgeLinear u (v j)‖^2:=by
    rw[mul_sum]
    apply sum_le_sum
    intro j _
    unfold g
    rw[norm_smul,Real.norm_eq_abs,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hc j) 2) (sq_nonneg _)
  exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans_eq (by ring)))

/-- At most N genuinely nonzero factors in the alpha field, regardless
of the number of available spatial scales. Both vector and exterior
energies obey the corresponding exact overlap bounds. -/
theorem actualProduct_alpha_overlap_point (a b:ι→V→ℝ)(χ:ι→ℝ)(x:V)(N:ℕ)
    (hN:((univ:Finset ι).filter (fun i=>χ i≠0)).card≤N)
    (hZero:∀i,χ i=0→gradient (radialExtension (b i)) x=0):
    ‖actualProductForm a b x‖^2≤(N:ℝ)*(∑i,‖a i x•gradient (radialExtension (b i)) x‖^2)∧
    actualProductExteriorEnergy a b x≤(N:ℝ)*(∑i,rootWedgeSquared (gradient (radialExtension (a i)) x) (gradient (radialExtension (b i)) x)):=by
  classical
  let g(i:ι):ℝ:=‖a i x•gradient (radialExtension (b i)) x‖
  have hG:((univ:Finset ι).filter (fun i=>g i≠0)).card≤N:=by
    refine (card_le_card ?_).trans hN
    intro i hi
    simp only[mem_filter] at hi ⊢
    exact ⟨hi.1,fun hz=>hi.2 (by simp[g,hZero i hz])⟩
  constructor
  · unfold actualProductForm
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (actualProduct_overlap_square g (fun _=>norm_nonneg _) N hG)
  · let u(i:ι):V:=gradient (radialExtension (a i)) x
    let v(i:ι):V:=gradient (radialExtension (b i)) x
    let c(k l:Fin (n+2))(i:ι):ℝ:=⟪coordinateVector k,v i⟫_ℝ*⟪u i,coordinateVector l⟫_ℝ-
      ⟪coordinateVector l,v i⟫_ℝ*⟪u i,coordinateVector k⟫_ℝ
    have hC(k l:Fin (n+2)):((univ:Finset ι).filter (fun i=>c k l i≠0)).card≤N:=by
      refine (card_le_card ?_).trans hN
      intro i hi
      simp only[mem_filter] at hi ⊢
      exact ⟨hi.1,fun hz=>hi.2 (by unfold c;rw[show v i=0 from hZero i hz];simp)⟩
    unfold actualProductExteriorEnergy actualProductExteriorComponent
    change (1/2:ℝ)*(∑k,∑l,(∑i,c k l i)^2)≤_
    calc
      _≤(1/2:ℝ)*(∑k,∑l,(N:ℝ)*(∑i,c k l i^2)):=mul_le_mul_of_nonneg_left
        (sum_le_sum fun k _=>sum_le_sum fun l _=>actualProduct_signed_overlap_square (c k l) N (hC k l)) (by norm_num)
      _=(N:ℝ)*(∑i,(1/2:ℝ)*(∑k,∑l,c k l i^2)):=by
        simp_rw[←mul_sum]
        have he:(∑k,∑l,∑i,c k l i^2)=∑i,∑k,∑l,c k l i^2:=by
          calc
            _=∑k,∑i,∑l,c k l i^2:=by apply sum_congr rfl;intro k _;rw[Finset.sum_comm]
            _=_:=Finset.sum_comm
        rw[he]
        ring
      _=_:=by
        congr 1
        apply sum_congr rfl
        intro i _
        exact actualProduct_coordinate_wedge_sq (u i) (v i)

end YauGap.Hodge
