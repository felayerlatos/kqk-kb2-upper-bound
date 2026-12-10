import SeamPacked
namespace OMA.S_oeis_a225551.Seam.Edge
open TimedHandoff StraightTurn
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open EdgeBridge (tr After)
abbrev Verified := ∀ i < count,leafOK node count i=true
def EdgePost (w q b : Pt) := ∀ {a n}, Fits n a frame → After n 35 (tr a w) (tr a q) (tr a b)
def links (w q b : Pt) (ids : List ℕ) := let zs:=allowed frame w q b
  guarded frame b && !zs.isEmpty && zs.all fun z => decide (z≠q) && ids.any fun i =>
    decide (i<count ∧ (node i).b=z ∧ (node i).w=w ∧ (node i).q=q ∧ (node i).d≤35)
theorem applyLinks (checked : Verified) {w q b} (ids : List ℕ) (valid : links w q b ids=true) : EdgePost w q b := by
  intro a n fit;simp only [links,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq,List.any_eq_true] at valid
  obtain ⟨⟨guard,live⟩,all⟩:=valid;constructor
  · obtain ⟨z,hz⟩:=List.exists_mem_of_ne_nil _ (by simpa using live : allowed frame w q b ≠ [])
    exact Or.inr ⟨_,(replies_iff fit guard).1 hz⟩
  · intro dest mv;obtain ⟨z,rfl⟩:=EdgeBridge.unshift a dest
    obtain ⟨safe,i,_,hi,hb,hw,hq,fuel⟩:=all z ((replies_iff fit guard).2 mv)
    exact ⟨by simpa using safe,by rw [← hw,← hq,← hb];exact bottom node count checked fit 35 i hi fuel⟩
private theorem root0 (checked : Verified) : EdgePost (-3,2) (2,1) (0,2) := applyLinks checked [8,18,85] (by decide +kernel)
private theorem root1 (checked : Verified) : EdgePost (-3,3) (2,1) (0,2) := applyLinks checked [137,142,152] (by decide +kernel)
private theorem root2 (checked : Verified) : EdgePost (-3,4) (2,1) (0,2) := applyLinks checked [153,193,266] (by decide +kernel)
private theorem root3 (checked : Verified) : EdgePost (-3,5) (2,1) (0,2) := applyLinks checked [267,385,492] (by decide +kernel)
private theorem root4 (checked : Verified) : EdgePost (-3,6) (2,1) (0,2) := applyLinks checked [787,814,1118] (by decide +kernel)
private theorem root5 (checked : Verified) : EdgePost (-2,2) (3,1) (0,2) := applyLinks checked [1126,1138] (by decide +kernel)
private theorem root6 (checked : Verified) : EdgePost (-2,3) (3,1) (0,2) := applyLinks checked [1141,1145] (by decide +kernel)
private theorem root7 (checked : Verified) : EdgePost (-2,4) (3,1) (0,2) := applyLinks checked [1146,1158,1167] (by decide +kernel)
private theorem root8 (checked : Verified) : EdgePost (-2,5) (3,1) (0,2) := applyLinks checked [1168,1188,1226,1261] (by decide +kernel)
private theorem root9 (checked : Verified) : EdgePost (-2,6) (3,1) (0,2) := applyLinks checked [1295,1636,1653,1794] (by decide +kernel)
private theorem root10 (checked : Verified) : EdgePost (-1,4) (4,1) (0,2) := applyLinks checked [1801,1827,1837] (by decide +kernel)
private theorem root11 (checked : Verified) : EdgePost (-1,5) (4,1) (0,2) := applyLinks checked [1885,1894,1915,1963,2002] (by decide +kernel)
private theorem root12 (checked : Verified) : EdgePost (-1,6) (4,1) (0,2) := applyLinks checked [2151,2355,2658,2673,2711] (by decide +kernel)
private theorem root13 (checked : Verified) : EdgePost (-4,2) (2,1) (0,2) := applyLinks checked [2713,2726,2764] (by decide +kernel)
private theorem root14 (checked : Verified) : EdgePost (-4,3) (2,1) (0,2) := applyLinks checked [2774,2784,2796] (by decide +kernel)
private theorem root15 (checked : Verified) : EdgePost (-4,4) (2,1) (0,2) := applyLinks checked [2802,2805,2837] (by decide +kernel)
private theorem root16 (checked : Verified) : EdgePost (-4,5) (2,1) (0,2) := applyLinks checked [2858,2863,2871] (by decide +kernel)
private theorem root17 (checked : Verified) : EdgePost (-4,6) (2,1) (0,2) := applyLinks checked [2916,2921,2936] (by decide +kernel)
private theorem root18 (checked : Verified) : EdgePost (-3,2) (3,1) (0,2) := applyLinks checked [2937,2942,2949,2950] (by decide +kernel)
private theorem root19 (checked : Verified) : EdgePost (-3,3) (3,1) (0,2) := applyLinks checked [2951,2952,2957,2963] (by decide +kernel)
private theorem root20 (checked : Verified) : EdgePost (-3,4) (3,1) (0,2) := applyLinks checked [2964,2965,2968,2979] (by decide +kernel)
private theorem root21 (checked : Verified) : EdgePost (-3,5) (3,1) (0,2) := applyLinks checked [2980,3009,3011,3015] (by decide +kernel)
private theorem root22 (checked : Verified) : EdgePost (-3,6) (3,1) (0,2) := applyLinks checked [3075,3076,3086,3107] (by decide +kernel)
private theorem root23 (checked : Verified) : EdgePost (-2,2) (4,1) (0,2) := applyLinks checked [3111,3119,3124] (by decide +kernel)
private theorem root24 (checked : Verified) : EdgePost (-2,3) (4,1) (0,2) := applyLinks checked [3128,3133,3136] (by decide +kernel)
private theorem root25 (checked : Verified) : EdgePost (-2,4) (4,1) (0,2) := applyLinks checked [3137,3138,3143,3146] (by decide +kernel)
private theorem root26 (checked : Verified) : EdgePost (-2,5) (4,1) (0,2) := applyLinks checked [3147,3148,3166,3171,3177] (by decide +kernel)
private theorem root27 (checked : Verified) : EdgePost (-2,6) (4,1) (0,2) := applyLinks checked [3194,3222,3224,3239,3282] (by decide +kernel)
private theorem root28 (checked : Verified) : EdgePost (-3,3) (2,2) (0,3) := applyLinks checked [3283,3284,3290] (by decide +kernel)
private theorem root29 (checked : Verified) : EdgePost (-3,4) (2,2) (0,3) := applyLinks checked [3291,3292,3296] (by decide +kernel)
private theorem root30 (checked : Verified) : EdgePost (-3,5) (2,2) (0,3) := applyLinks checked [3299,3301,3436] (by decide +kernel)
private theorem root31 (checked : Verified) : EdgePost (-3,6) (2,2) (0,3) := applyLinks checked [3437,3573,3577] (by decide +kernel)
private theorem root32 (checked : Verified) : EdgePost (-3,7) (2,2) (0,3) := applyLinks checked [3598,3601,3614] (by decide +kernel)
private theorem root33 (checked : Verified) : EdgePost (-2,3) (3,2) (0,3) := applyLinks checked [3618,3619] (by decide +kernel)
private theorem root34 (checked : Verified) : EdgePost (-2,4) (3,2) (0,3) := applyLinks checked [3624,3626] (by decide +kernel)
private theorem root35 (checked : Verified) : EdgePost (-2,5) (3,2) (0,3) := applyLinks checked [3627,3628,3629] (by decide +kernel)
private theorem root36 (checked : Verified) : EdgePost (-2,6) (3,2) (0,3) := applyLinks checked [3643,3646,3675,3680] (by decide +kernel)
private theorem root37 (checked : Verified) : EdgePost (-2,7) (3,2) (0,3) := applyLinks checked [4096,4107,4126,4137] (by decide +kernel)
private theorem root38 (checked : Verified) : EdgePost (-1,5) (4,2) (0,3) := applyLinks checked [4138,4164,4208] (by decide +kernel)
private theorem root39 (checked : Verified) : EdgePost (-1,6) (4,2) (0,3) := applyLinks checked [4300,4301,4303,4304,4325] (by decide +kernel)
private theorem root40 (checked : Verified) : EdgePost (-1,7) (4,2) (0,3) := applyLinks checked [4564,4785,4790,5374,5391] (by decide +kernel)
private theorem root41 (checked : Verified) : EdgePost (-4,3) (2,2) (0,3) := applyLinks checked [5393,5408,5430] (by decide +kernel)
private theorem root42 (checked : Verified) : EdgePost (-4,4) (2,2) (0,3) := applyLinks checked [5431,5434,5439] (by decide +kernel)
private theorem root43 (checked : Verified) : EdgePost (-4,5) (2,2) (0,3) := applyLinks checked [5440,5457,5470] (by decide +kernel)
private theorem root44 (checked : Verified) : EdgePost (-4,6) (2,2) (0,3) := applyLinks checked [5471,5482,5492] (by decide +kernel)
private theorem root45 (checked : Verified) : EdgePost (-4,7) (2,2) (0,3) := applyLinks checked [5589,5708,5719] (by decide +kernel)
private theorem root46 (checked : Verified) : EdgePost (-3,3) (3,2) (0,3) := applyLinks checked [5720,5724,5732,5740] (by decide +kernel)
private theorem root47 (checked : Verified) : EdgePost (-3,4) (3,2) (0,3) := applyLinks checked [5741,5745,5748,5750] (by decide +kernel)
private theorem root48 (checked : Verified) : EdgePost (-3,5) (3,2) (0,3) := applyLinks checked [4098,4103,5753,5754] (by decide +kernel)
private theorem root49 (checked : Verified) : EdgePost (-3,6) (3,2) (0,3) := applyLinks checked [5755,5781,5786,5787] (by decide +kernel)
private theorem root50 (checked : Verified) : EdgePost (-3,7) (3,2) (0,3) := applyLinks checked [5788,5789,5794,5801] (by decide +kernel)
private theorem root51 (checked : Verified) : EdgePost (-2,3) (4,2) (0,3) := applyLinks checked [5806,5807,5818] (by decide +kernel)
private theorem root52 (checked : Verified) : EdgePost (-2,4) (4,2) (0,3) := applyLinks checked [5822,5823,5826] (by decide +kernel)
private theorem root53 (checked : Verified) : EdgePost (-2,5) (4,2) (0,3) := applyLinks checked [5827,5832,5833,5836] (by decide +kernel)
private theorem root54 (checked : Verified) : EdgePost (-2,6) (4,2) (0,3) := applyLinks checked [5837,5838,5839,5840,5848] (by decide +kernel)
private theorem root55 (checked : Verified) : EdgePost (-2,7) (4,2) (0,3) := applyLinks checked [5867,5890,5891,5936,5943] (by decide +kernel)
private theorem root56 (checked : Verified) : EdgePost (-3,4) (2,3) (0,4) := applyLinks checked [5944,5946,5952] (by decide +kernel)
private theorem root57 (checked : Verified) : EdgePost (-3,5) (2,3) (0,4) := applyLinks checked [5953,5954,5958] (by decide +kernel)
private theorem root58 (checked : Verified) : EdgePost (-3,6) (2,3) (0,4) := applyLinks checked [5959,5991,5995] (by decide +kernel)
private theorem root59 (checked : Verified) : EdgePost (-3,7) (2,3) (0,4) := applyLinks checked [6000,6170,6186] (by decide +kernel)
private theorem root60 (checked : Verified) : EdgePost (-3,8) (2,3) (0,4) := applyLinks checked [6219,6240,6370] (by decide +kernel)
private theorem root61 (checked : Verified) : EdgePost (-2,4) (3,3) (0,4) := applyLinks checked [6375,6379] (by decide +kernel)
private theorem root62 (checked : Verified) : EdgePost (-2,5) (3,3) (0,4) := applyLinks checked [6382,6387] (by decide +kernel)
private theorem root63 (checked : Verified) : EdgePost (-2,6) (3,3) (0,4) := applyLinks checked [6388,6389,6390] (by decide +kernel)
private theorem root64 (checked : Verified) : EdgePost (-2,7) (3,3) (0,4) := applyLinks checked [6391,6392,6393,6395] (by decide +kernel)
private theorem root65 (checked : Verified) : EdgePost (-2,8) (3,3) (0,4) := applyLinks checked [6408,6457,6715,6716] (by decide +kernel)
private theorem root66 (checked : Verified) : EdgePost (-1,6) (4,3) (0,4) := applyLinks checked [6717,6718,6789] (by decide +kernel)
private theorem root67 (checked : Verified) : EdgePost (-1,7) (4,3) (0,4) := applyLinks checked [6802,6803,6804,6805,6835] (by decide +kernel)
private theorem root68 (checked : Verified) : EdgePost (-1,8) (4,3) (0,4) := applyLinks checked [7304,7353,7435,7437,7461] (by decide +kernel)
private theorem root69 (checked : Verified) : EdgePost (-4,4) (2,3) (0,4) := applyLinks checked [7463,7472,7493] (by decide +kernel)
private theorem root70 (checked : Verified) : EdgePost (-4,5) (2,3) (0,4) := applyLinks checked [7494,7506,7511] (by decide +kernel)
private theorem root71 (checked : Verified) : EdgePost (-4,6) (2,3) (0,4) := applyLinks checked [7512,7552,7558] (by decide +kernel)
private theorem root72 (checked : Verified) : EdgePost (-4,7) (2,3) (0,4) := applyLinks checked [7564,7584,7591] (by decide +kernel)
private theorem root73 (checked : Verified) : EdgePost (-4,8) (2,3) (0,4) := applyLinks checked [7598,7603,7618] (by decide +kernel)
private theorem root74 (checked : Verified) : EdgePost (-3,4) (3,3) (0,4) := applyLinks checked [7619,7641,7657,7664] (by decide +kernel)
private theorem root75 (checked : Verified) : EdgePost (-3,5) (3,3) (0,4) := applyLinks checked [7665,7667,7672,7678] (by decide +kernel)
private theorem root76 (checked : Verified) : EdgePost (-3,6) (3,3) (0,4) := applyLinks checked [7679,7680,7685,7686] (by decide +kernel)
private theorem root77 (checked : Verified) : EdgePost (-3,7) (3,3) (0,4) := applyLinks checked [7705,7723,7733,7734] (by decide +kernel)
private theorem root78 (checked : Verified) : EdgePost (-3,8) (3,3) (0,4) := applyLinks checked [7735,7736,7774,7777] (by decide +kernel)
private theorem root79 (checked : Verified) : EdgePost (-2,4) (4,3) (0,4) := applyLinks checked [7786,7787,7796] (by decide +kernel)
private theorem root80 (checked : Verified) : EdgePost (-2,5) (4,3) (0,4) := applyLinks checked [7809,7810,7816] (by decide +kernel)
private theorem root81 (checked : Verified) : EdgePost (-2,6) (4,3) (0,4) := applyLinks checked [7817,7820,7821,7826] (by decide +kernel)
private theorem root82 (checked : Verified) : EdgePost (-2,7) (4,3) (0,4) := applyLinks checked [7827,7828,7829,7830,7984] (by decide +kernel)
private theorem root83 (checked : Verified) : EdgePost (-2,8) (4,3) (0,4) := applyLinks checked [7985,7986,8008,8009,8014] (by decide +kernel)
private theorem root84 (checked : Verified) : EdgePost (-3,5) (2,4) (0,5) := applyLinks checked [8015,8017,8026] (by decide +kernel)
private theorem root85 (checked : Verified) : EdgePost (-3,6) (2,4) (0,5) := applyLinks checked [8027,8028,8032] (by decide +kernel)
private theorem root86 (checked : Verified) : EdgePost (-3,7) (2,4) (0,5) := applyLinks checked [8037,8050,8054] (by decide +kernel)
private theorem root87 (checked : Verified) : EdgePost (-3,8) (2,4) (0,5) := applyLinks checked [8055,8062,8070] (by decide +kernel)
private theorem root88 (checked : Verified) : EdgePost (-3,9) (2,4) (0,5) := applyLinks checked [8087,8096,8123] (by decide +kernel)
private theorem root89 (checked : Verified) : EdgePost (-2,5) (3,4) (0,5) := applyLinks checked [8127,8133] (by decide +kernel)
private theorem root90 (checked : Verified) : EdgePost (-2,6) (3,4) (0,5) := applyLinks checked [8136,8137] (by decide +kernel)
private theorem root91 (checked : Verified) : EdgePost (-2,7) (3,4) (0,5) := applyLinks checked [8138,8145,8146] (by decide +kernel)
private theorem root92 (checked : Verified) : EdgePost (-2,8) (3,4) (0,5) := applyLinks checked [8155,8157,8170,8002] (by decide +kernel)
private theorem root93 (checked : Verified) : EdgePost (-2,9) (3,4) (0,5) := applyLinks checked [8183,8184,8549,8571] (by decide +kernel)
private theorem root94 (checked : Verified) : EdgePost (-1,7) (4,4) (0,5) := applyLinks checked [8572,8721,8724] (by decide +kernel)
private theorem root95 (checked : Verified) : EdgePost (-1,8) (4,4) (0,5) := applyLinks checked [8725,8726,8727,8728,8731] (by decide +kernel)
private theorem root96 (checked : Verified) : EdgePost (-1,9) (4,4) (0,5) := applyLinks checked [8739,8748,8833,8871,9539] (by decide +kernel)
private theorem root97 (checked : Verified) : EdgePost (-4,5) (2,4) (0,5) := applyLinks checked [9540,9548,9567] (by decide +kernel)
private theorem root98 (checked : Verified) : EdgePost (-4,6) (2,4) (0,5) := applyLinks checked [9569,9580,9586] (by decide +kernel)
private theorem root99 (checked : Verified) : EdgePost (-4,7) (2,4) (0,5) := applyLinks checked [9588,9594,9598] (by decide +kernel)
private theorem root100 (checked : Verified) : EdgePost (-4,8) (2,4) (0,5) := applyLinks checked [9601,9606,9613] (by decide +kernel)
private theorem root101 (checked : Verified) : EdgePost (-4,9) (2,4) (0,5) := applyLinks checked [9614,9623,9626] (by decide +kernel)
private theorem root102 (checked : Verified) : EdgePost (-3,5) (3,4) (0,5) := applyLinks checked [9627,9639,9648,9656] (by decide +kernel)
private theorem root103 (checked : Verified) : EdgePost (-3,6) (3,4) (0,5) := applyLinks checked [9657,9668,9673,9679] (by decide +kernel)
private theorem root104 (checked : Verified) : EdgePost (-3,7) (3,4) (0,5) := applyLinks checked [8172,8180,9684,9690] (by decide +kernel)
private theorem root105 (checked : Verified) : EdgePost (-3,8) (3,4) (0,5) := applyLinks checked [9693,9694,9712,9713] (by decide +kernel)
private theorem root106 (checked : Verified) : EdgePost (-3,9) (3,4) (0,5) := applyLinks checked [9714,9715,9765,9813] (by decide +kernel)
private theorem root107 (checked : Verified) : EdgePost (-2,5) (4,4) (0,5) := applyLinks checked [9829,9839,9858] (by decide +kernel)
private theorem root108 (checked : Verified) : EdgePost (-2,6) (4,4) (0,5) := applyLinks checked [9861,9862,9866] (by decide +kernel)
private theorem root109 (checked : Verified) : EdgePost (-2,7) (4,4) (0,5) := applyLinks checked [9867,9868,9869,9872] (by decide +kernel)
private theorem root110 (checked : Verified) : EdgePost (-2,8) (4,4) (0,5) := applyLinks checked [9875,8736,8738,9876,8835] (by decide +kernel)
private theorem root111 (checked : Verified) : EdgePost (-2,9) (4,4) (0,5) := applyLinks checked [9877,9878,9893,9914,9978] (by decide +kernel)
private theorem root112 (checked : Verified) : EdgePost (-3,6) (2,5) (0,6) := applyLinks checked [9979,9980,9984] (by decide +kernel)
private theorem root113 (checked : Verified) : EdgePost (-3,7) (2,5) (0,6) := applyLinks checked [9985,9986,9990] (by decide +kernel)
private theorem root114 (checked : Verified) : EdgePost (-3,8) (2,5) (0,6) := applyLinks checked [9720,9991,9992] (by decide +kernel)
private theorem root115 (checked : Verified) : EdgePost (-3,9) (2,5) (0,6) := applyLinks checked [9716,9728,9764] (by decide +kernel)
private theorem root116 (checked : Verified) : EdgePost (-3,10) (2,5) (0,6) := applyLinks checked [10023,10025,10043] (by decide +kernel)
private theorem root117 (checked : Verified) : EdgePost (-2,6) (3,5) (0,6) := applyLinks checked [10045,10051] (by decide +kernel)
private theorem root118 (checked : Verified) : EdgePost (-2,7) (3,5) (0,6) := applyLinks checked [10053,10054] (by decide +kernel)
private theorem root119 (checked : Verified) : EdgePost (-2,8) (3,5) (0,6) := applyLinks checked [10055,10058,10059] (by decide +kernel)
private theorem root120 (checked : Verified) : EdgePost (-2,9) (3,5) (0,6) := applyLinks checked [10067,10068,10115,10126] (by decide +kernel)
private theorem root121 (checked : Verified) : EdgePost (-2,10) (3,5) (0,6) := applyLinks checked [10135,10136,10166,10174] (by decide +kernel)
private theorem root122 (checked : Verified) : EdgePost (-1,8) (4,5) (0,6) := applyLinks checked [10183,10194,10198] (by decide +kernel)
private theorem root123 (checked : Verified) : EdgePost (-1,9) (4,5) (0,6) := applyLinks checked [10207,10208,10212,10215,10227] (by decide +kernel)
private theorem root124 (checked : Verified) : EdgePost (-1,10) (4,5) (0,6) := applyLinks checked [10237,10623,10744,10779,10804] (by decide +kernel)
private theorem root125 (checked : Verified) : EdgePost (-4,6) (2,5) (0,6) := applyLinks checked [10806,10816,10829] (by decide +kernel)
private theorem root126 (checked : Verified) : EdgePost (-4,7) (2,5) (0,6) := applyLinks checked [10830,10842,10846] (by decide +kernel)
private theorem root127 (checked : Verified) : EdgePost (-4,8) (2,5) (0,6) := applyLinks checked [10848,10850,10857] (by decide +kernel)
private theorem root128 (checked : Verified) : EdgePost (-4,9) (2,5) (0,6) := applyLinks checked [10858,10859,10866] (by decide +kernel)
private theorem root129 (checked : Verified) : EdgePost (-4,10) (2,5) (0,6) := applyLinks checked [10983,11172,11188] (by decide +kernel)
private theorem root130 (checked : Verified) : EdgePost (-3,6) (3,5) (0,6) := applyLinks checked [11189,11203,11217,11220] (by decide +kernel)
private theorem root131 (checked : Verified) : EdgePost (-3,7) (3,5) (0,6) := applyLinks checked [11221,11226,11231,11235] (by decide +kernel)
private theorem root132 (checked : Verified) : EdgePost (-3,8) (3,5) (0,6) := applyLinks checked [10128,10131,11244,11245] (by decide +kernel)
private theorem root133 (checked : Verified) : EdgePost (-3,9) (3,5) (0,6) := applyLinks checked [11250,11251,11267,11294] (by decide +kernel)
private theorem root134 (checked : Verified) : EdgePost (-3,10) (3,5) (0,6) := applyLinks checked [11295,11296,11298,11299] (by decide +kernel)
private theorem root135 (checked : Verified) : EdgePost (-2,6) (4,5) (0,6) := applyLinks checked [11305,11314,11323] (by decide +kernel)
private theorem root136 (checked : Verified) : EdgePost (-2,7) (4,5) (0,6) := applyLinks checked [11325,11334,11342] (by decide +kernel)
private theorem root137 (checked : Verified) : EdgePost (-2,8) (4,5) (0,6) := applyLinks checked [11343,10206,11346,11354] (by decide +kernel)
private theorem root138 (checked : Verified) : EdgePost (-2,9) (4,5) (0,6) := applyLinks checked [11355,10230,10236,11356,11361] (by decide +kernel)
private theorem root139 (checked : Verified) : EdgePost (-2,10) (4,5) (0,6) := applyLinks checked [11362,11400,11448,11453,11467] (by decide +kernel)
private theorem root140 (checked : Verified) : EdgePost (-3,7) (2,6) (0,7) := applyLinks checked [11468,11469,11473] (by decide +kernel)
private theorem root141 (checked : Verified) : EdgePost (-3,8) (2,6) (0,7) := applyLinks checked [11474,9888,11478] (by decide +kernel)
private theorem root142 (checked : Verified) : EdgePost (-3,9) (2,6) (0,7) := applyLinks checked [11479,11489,11490] (by decide +kernel)
private theorem root143 (checked : Verified) : EdgePost (-3,10) (2,6) (0,7) := applyLinks checked [11493,11503,11507] (by decide +kernel)
private theorem root144 (checked : Verified) : EdgePost (-3,11) (2,6) (0,7) := applyLinks checked [11531,11539,11553] (by decide +kernel)
private theorem root145 (checked : Verified) : EdgePost (-2,7) (3,6) (0,7) := applyLinks checked [11555,11561] (by decide +kernel)
private theorem root146 (checked : Verified) : EdgePost (-2,8) (3,6) (0,7) := applyLinks checked [11563,11566] (by decide +kernel)
private theorem root147 (checked : Verified) : EdgePost (-2,9) (3,6) (0,7) := applyLinks checked [10758,10760,10764] (by decide +kernel)
private theorem root148 (checked : Verified) : EdgePost (-2,10) (3,6) (0,7) := applyLinks checked [11569,11570,11581,11452] (by decide +kernel)
private theorem root149 (checked : Verified) : EdgePost (-2,11) (3,6) (0,7) := applyLinks checked [11817,12240,12503,12504] (by decide +kernel)
private theorem root150 (checked : Verified) : EdgePost (-1,9) (4,6) (0,7) := applyLinks checked [12505,12508,12512] (by decide +kernel)
private theorem root151 (checked : Verified) : EdgePost (-1,10) (4,6) (0,7) := applyLinks checked [12518,12519,12520,12530,12535] (by decide +kernel)
private theorem root152 (checked : Verified) : EdgePost (-1,11) (4,6) (0,7) := applyLinks checked [12619,12692,12904,13059,13126] (by decide +kernel)
private theorem root153 (checked : Verified) : EdgePost (-4,7) (2,6) (0,7) := applyLinks checked [13127,13130,13142] (by decide +kernel)
private theorem root154 (checked : Verified) : EdgePost (-4,8) (2,6) (0,7) := applyLinks checked [11495,11496,13150] (by decide +kernel)
private theorem root155 (checked : Verified) : EdgePost (-4,9) (2,6) (0,7) := applyLinks checked [13151,13153,13154] (by decide +kernel)
private theorem root156 (checked : Verified) : EdgePost (-4,10) (2,6) (0,7) := applyLinks checked [13155,13156,13171] (by decide +kernel)
private theorem root157 (checked : Verified) : EdgePost (-4,11) (2,6) (0,7) := applyLinks checked [13546,13709,13719] (by decide +kernel)
private theorem root158 (checked : Verified) : EdgePost (-3,7) (3,6) (0,7) := applyLinks checked [13720,13724,13729,13732] (by decide +kernel)
private theorem root159 (checked : Verified) : EdgePost (-3,8) (3,6) (0,7) := applyLinks checked [13733,13736,13751,13752] (by decide +kernel)
private theorem root160 (checked : Verified) : EdgePost (-3,9) (3,6) (0,7) := applyLinks checked [13753,13756,13760,13765] (by decide +kernel)
private theorem root161 (checked : Verified) : EdgePost (-3,10) (3,6) (0,7) := applyLinks checked [13766,13778,13783,13784] (by decide +kernel)
private theorem root162 (checked : Verified) : EdgePost (-3,11) (3,6) (0,7) := applyLinks checked [13817,13878,13901,13905] (by decide +kernel)
private theorem root163 (checked : Verified) : EdgePost (-2,7) (4,6) (0,7) := applyLinks checked [13910,13916,13977] (by decide +kernel)
private theorem root164 (checked : Verified) : EdgePost (-2,8) (4,6) (0,7) := applyLinks checked [13979,13980,13985] (by decide +kernel)
private theorem root165 (checked : Verified) : EdgePost (-2,9) (4,6) (0,7) := applyLinks checked [13986,13989,13990,13999] (by decide +kernel)
private theorem root166 (checked : Verified) : EdgePost (-2,10) (4,6) (0,7) := applyLinks checked [14000,14001,14003,14008,14020] (by decide +kernel)
private theorem root167 (checked : Verified) : EdgePost (-2,11) (4,6) (0,7) := applyLinks checked [14025,14035,14083,14121,14141] (by decide +kernel)
theorem edge2 (checked : Verified) {h v l : ℤ} (hh : 2≤h ∧ h≤3) (hv : 2≤v ∧ v≤4) (hl : 0≤l ∧ l≤4) (far : v-h-3 ≤ -2 ∨ 2≤l) :
    EdgePost (v-h-3,2+l) (v,2-1) (0,2) := by
  obtain ⟨h1,h2⟩:=hh;obtain ⟨v1,v2⟩:=hv;obtain ⟨l1,l2⟩:=hl
  interval_cases h <;> interval_cases v <;> interval_cases l <;> first | omega | exact root0 checked | exact root1 checked | exact root2 checked | exact root3 checked | exact root4 checked | exact root5 checked | exact root6 checked | exact root7 checked | exact root8 checked | exact root9 checked | exact root10 checked | exact root11 checked | exact root12 checked | exact root13 checked | exact root14 checked | exact root15 checked | exact root16 checked | exact root17 checked | exact root18 checked | exact root19 checked | exact root20 checked | exact root21 checked | exact root22 checked | exact root23 checked | exact root24 checked | exact root25 checked | exact root26 checked | exact root27 checked
theorem edge3 (checked : Verified) {h v l : ℤ} (hh : 2≤h ∧ h≤3) (hv : 2≤v ∧ v≤4) (hl : 0≤l ∧ l≤4) (far : v-h-3 ≤ -2 ∨ 2≤l) :
    EdgePost (v-h-3,3+l) (v,3-1) (0,3) := by
  obtain ⟨h1,h2⟩:=hh;obtain ⟨v1,v2⟩:=hv;obtain ⟨l1,l2⟩:=hl
  interval_cases h <;> interval_cases v <;> interval_cases l <;> first | omega | exact root28 checked | exact root29 checked | exact root30 checked | exact root31 checked | exact root32 checked | exact root33 checked | exact root34 checked | exact root35 checked | exact root36 checked | exact root37 checked | exact root38 checked | exact root39 checked | exact root40 checked | exact root41 checked | exact root42 checked | exact root43 checked | exact root44 checked | exact root45 checked | exact root46 checked | exact root47 checked | exact root48 checked | exact root49 checked | exact root50 checked | exact root51 checked | exact root52 checked | exact root53 checked | exact root54 checked | exact root55 checked
theorem edge4 (checked : Verified) {h v l : ℤ} (hh : 2≤h ∧ h≤3) (hv : 2≤v ∧ v≤4) (hl : 0≤l ∧ l≤4) (far : v-h-3 ≤ -2 ∨ 2≤l) :
    EdgePost (v-h-3,4+l) (v,4-1) (0,4) := by
  obtain ⟨h1,h2⟩:=hh;obtain ⟨v1,v2⟩:=hv;obtain ⟨l1,l2⟩:=hl
  interval_cases h <;> interval_cases v <;> interval_cases l <;> first | omega | exact root56 checked | exact root57 checked | exact root58 checked | exact root59 checked | exact root60 checked | exact root61 checked | exact root62 checked | exact root63 checked | exact root64 checked | exact root65 checked | exact root66 checked | exact root67 checked | exact root68 checked | exact root69 checked | exact root70 checked | exact root71 checked | exact root72 checked | exact root73 checked | exact root74 checked | exact root75 checked | exact root76 checked | exact root77 checked | exact root78 checked | exact root79 checked | exact root80 checked | exact root81 checked | exact root82 checked | exact root83 checked
theorem edge5 (checked : Verified) {h v l : ℤ} (hh : 2≤h ∧ h≤3) (hv : 2≤v ∧ v≤4) (hl : 0≤l ∧ l≤4) (far : v-h-3 ≤ -2 ∨ 2≤l) :
    EdgePost (v-h-3,5+l) (v,5-1) (0,5) := by
  obtain ⟨h1,h2⟩:=hh;obtain ⟨v1,v2⟩:=hv;obtain ⟨l1,l2⟩:=hl
  interval_cases h <;> interval_cases v <;> interval_cases l <;> first | omega | exact root84 checked | exact root85 checked | exact root86 checked | exact root87 checked | exact root88 checked | exact root89 checked | exact root90 checked | exact root91 checked | exact root92 checked | exact root93 checked | exact root94 checked | exact root95 checked | exact root96 checked | exact root97 checked | exact root98 checked | exact root99 checked | exact root100 checked | exact root101 checked | exact root102 checked | exact root103 checked | exact root104 checked | exact root105 checked | exact root106 checked | exact root107 checked | exact root108 checked | exact root109 checked | exact root110 checked | exact root111 checked
theorem edge6 (checked : Verified) {h v l : ℤ} (hh : 2≤h ∧ h≤3) (hv : 2≤v ∧ v≤4) (hl : 0≤l ∧ l≤4) (far : v-h-3 ≤ -2 ∨ 2≤l) :
    EdgePost (v-h-3,6+l) (v,6-1) (0,6) := by
  obtain ⟨h1,h2⟩:=hh;obtain ⟨v1,v2⟩:=hv;obtain ⟨l1,l2⟩:=hl
  interval_cases h <;> interval_cases v <;> interval_cases l <;> first | omega | exact root112 checked | exact root113 checked | exact root114 checked | exact root115 checked | exact root116 checked | exact root117 checked | exact root118 checked | exact root119 checked | exact root120 checked | exact root121 checked | exact root122 checked | exact root123 checked | exact root124 checked | exact root125 checked | exact root126 checked | exact root127 checked | exact root128 checked | exact root129 checked | exact root130 checked | exact root131 checked | exact root132 checked | exact root133 checked | exact root134 checked | exact root135 checked | exact root136 checked | exact root137 checked | exact root138 checked | exact root139 checked
theorem edge7 (checked : Verified) {h v l : ℤ} (hh : 2≤h ∧ h≤3) (hv : 2≤v ∧ v≤4) (hl : 0≤l ∧ l≤4) (far : v-h-3 ≤ -2 ∨ 2≤l) :
    EdgePost (v-h-3,7+l) (v,7-1) (0,7) := by
  obtain ⟨h1,h2⟩:=hh;obtain ⟨v1,v2⟩:=hv;obtain ⟨l1,l2⟩:=hl
  interval_cases h <;> interval_cases v <;> interval_cases l <;> first | omega | exact root140 checked | exact root141 checked | exact root142 checked | exact root143 checked | exact root144 checked | exact root145 checked | exact root146 checked | exact root147 checked | exact root148 checked | exact root149 checked | exact root150 checked | exact root151 checked | exact root152 checked | exact root153 checked | exact root154 checked | exact root155 checked | exact root156 checked | exact root157 checked | exact root158 checked | exact root159 checked | exact root160 checked | exact root161 checked | exact root162 checked | exact root163 checked | exact root164 checked | exact root165 checked | exact root166 checked | exact root167 checked
theorem edgePost (checked : Verified) {f h v l : ℤ} (hf : 2≤f ∧ f≤7) (hh : 2≤h ∧ h≤3) (hv : 2≤v ∧ v≤4) (hl : 0≤l ∧ l≤4) (far : v-h-3 ≤ -2 ∨ 2≤l) :
    EdgePost (v-h-3,f+l) (v,f-1) (0,f) := by
  obtain ⟨f1,f2⟩:=hf;interval_cases f <;> first | exact edge2 checked hh hv hl far | exact edge3 checked hh hv hl far | exact edge4 checked hh hv hl far | exact edge5 checked hh hv hl far | exact edge6 checked hh hv hl far | exact edge7 checked hh hv hl far
#print axioms edgePost
end OMA.S_oeis_a225551.Seam.Edge
