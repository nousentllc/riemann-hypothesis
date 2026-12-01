import FamilyRows
import Chunk0NextLift00
namespace FM06.Chunk0NextSum_116
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_29 : terms 116 entries 0 29 = (75271049510758224890321/30113481216000000000000 : Rat) := by
  decide +kernel
theorem s_29_29 : terms 116 entries 29 29 = (594258123489436553584113/1247600733331456000000000 : Rat) := by
  decide +kernel
theorem s_0_58 : terms 116 entries 0 58 = (134461829163385219962717641981677/45183576008607009792000000000000 : Rat) := by
  rw [terms_split 116 entries 0 29 29, s_0_29, s_29_29]
  decide +kernel
theorem s_58_29 : terms 116 entries 58 29 = (3925335906071987482387610861/21901986444705822720000000000 : Rat) := by
  decide +kernel
theorem s_87_30 : terms 116 entries 87 30 = (5269600438847887159769100537/140594070339766231040000000000 : Rat) := by
  decide +kernel
theorem s_58_59 : terms 116 entries 58 59 = (2247082670616100817538912573578595144710123/10369374403244803864190925199073280000000000 : Rat) := by
  rw [terms_split 116 entries 58 29 30, s_58_29, s_87_30]
  decide +kernel
theorem s_0_117 : terms 116 entries 0 117 = (104939517680950899723985241515728847778608748058586037825357/32869565521641210729026814124436891598422575872000000000000 : Rat) := by
  rw [terms_split 116 entries 0 58 59, s_0_58, s_58_59]
  decide +kernel
theorem cesaro : cesLo 116 = (104939517680950899723985241515728847778608748058586037825357/32869565521641210729026814124436891598422575872000000000000 : Rat) := by
  rw [ces_terms_cap 116 700 (by decide), primes_eq, entries_eq]
  exact s_0_117
end FM06.Chunk0NextSum_116
namespace FM06.Lower.C0.Chunk0Next.N116
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨116, (11293509/1048576 : Rat), (5646755/524288 : Rat), (24336397500333/5120000000000 : Rat), (760620726681/160000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (104939517680950899723985241515728847778608748058586037825357/32869565521641210729026814124436891598422575872000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (612027299797/80000000000 : Rat)
theorem core_eq : coreData 116 = base := by
  unfold coreData; simp only [show 116<NP by decide,ite_true,FM06.Chunk0NextSum_116.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((377717765557+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,230533052288), (3,146633308328), (5,92922031848), (7,78600781877), (11,62557214818), (13,57450636547), (17,50072204153), (19,47288140971), (23,42851372765), (29,38006232263), (31,36712594126), (37,33484090501), (41,31736770009), (43,30956824145), (47,29548474724), (53,27740227243), (59,26216223568), (61,25756709998), (67,24509147789), (71,23764649857), (73,23415856074), (79,22448500381), (83,21862578823), (89,21058556413), (97,20103678482), (101,19667892315), (103,19462302782), (107,19061733480), (109,18871451304), (113,18504785448)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 2048 2100 377717765557 weights = [2052, 2058, 2064, 2070, 2080, 2088, 2090] := by decide +kernel
theorem family (q : Nat) (lo : 2048≤q) (hi : q<2100) :
    sumDiv q (wList anchor) 0 ≤ 377717765557 ∨ Ankeny.Checker.checkGen q 116=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=377717765557) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2052.fallback
    · exact Q2058.fallback
    · exact Q2064.fallback
    · exact Q2070.fallback
    · exact Q2080.fallback
    · exact Q2088.fallback
    · exact Q2090.fallback
def rowData : List FM06.LowerRows.Row := [⟨2048,2050,11264,11265⟩, ⟨2050,2052,11265,11266⟩, ⟨2052,2054,11266,11268⟩, ⟨2054,2056,11268,11269⟩, ⟨2056,2058,11269,11271⟩, ⟨2058,2060,11271,11272⟩, ⟨2060,2062,11272,11274⟩, ⟨2062,2064,11274,11275⟩, ⟨2064,2066,11275,11276⟩, ⟨2066,2068,11276,11278⟩, ⟨2068,2070,11278,11279⟩, ⟨2070,2072,11279,11281⟩, ⟨2072,2074,11281,11282⟩, ⟨2074,2076,11282,11284⟩, ⟨2076,2078,11284,11285⟩, ⟨2078,2080,11285,11286⟩, ⟨2080,2082,11286,11288⟩, ⟨2082,2084,11288,11289⟩, ⟨2084,2086,11289,11291⟩, ⟨2086,2088,11291,11292⟩, ⟨2088,2090,11292,11293⟩, ⟨2090,2092,11293,11295⟩, ⟨2092,2094,11295,11296⟩, ⟨2094,2096,11296,11298⟩, ⟨2096,2098,11298,11299⟩, ⟨2098,2100,11299,11301⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 2048 2100) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N116
namespace FM06.Chunk0NextSum_117
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_29 : terms 117 entries 0 29 = (216456193066138069127/86532992000000000000 : Rat) := by
  decide +kernel
theorem s_29_30 : terms 117 entries 29 30 = (279779824281933237011711/584812843749120000000000 : Rat) := by
  decide +kernel
theorem s_0_59 : terms 117 entries 0 59 = (16829971775721728697462638423519/5647947001075876224000000000000 : Rat) := by
  rw [terms_split 117 entries 0 29 30, s_0_29, s_29_30]
  decide +kernel
theorem s_59_29 : terms 117 entries 59 29 = (44560965421566854851817131/245453296363082496000000000 : Rat) := by
  decide +kernel
theorem s_88_30 : terms 117 entries 88 30 = (942264052913631500755431551/23634348031253806080000000000 : Rat) := by
  decide +kernel
theorem s_59_59 : terms 117 entries 59 59 = (128650959857178121421211438253569492887639/581042531216303664803801843051520000000000 : Rat) := by
  rw [terms_split 117 entries 59 29 30, s_59_29, s_88_30]
  decide +kernel
theorem s_0_118 : terms 117 entries 0 118 = (26305947525478726652528712080991170225097923307890148689633/8217391380410302682256703531109222899605643968000000000000 : Rat) := by
  rw [terms_split 117 entries 0 59 59, s_0_59, s_59_59]
  decide +kernel
theorem cesaro : cesLo 117 = (26305947525478726652528712080991170225097923307890148689633/8217391380410302682256703531109222899605643968000000000000 : Rat) := by
  rw [ces_terms_cap 117 700 (by decide), primes_eq, entries_eq]
  exact s_0_118
end FM06.Chunk0NextSum_117
namespace FM06.Lower.C0.Chunk0Next.N117
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨117, (11342083/1048576 : Rat), (2835521/262144 : Rat), (9752580826821/2048000000000 : Rat), (190507170473/40000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (26305947525478726652528712080991170225097923307890148689633/8217391380410302682256703531109222899605643968000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1229144899203/160000000000 : Rat)
theorem core_eq : coreData 117 = base := by
  unfold coreData; simp only [show 117<NP by decide,ite_true,FM06.Chunk0NextSum_117.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((380483885510+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,231266886607), (3,147146387094), (5,93232281366), (7,78873475145), (11,62787585612), (13,57667442198), (17,50269280435), (19,47477720502), (23,43028925972), (29,38170507629), (31,36873291552), (37,33635785143), (41,31883539460), (43,31101382024), (47,29689015005), (53,27875557081), (59,26347112454), (61,25886248205), (67,24634996858), (71,23888276291), (73,23538436033), (79,22568157478), (83,21980450764), (89,21173958903), (97,20216115418), (101,19778962238), (103,19572727111), (107,19170888920), (109,18980002723), (113,18612166914)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 2100 2168 380483885510 weights = [2100, 2106, 2112, 2124, 2130, 2136, 2142, 2160, 2166] := by decide +kernel
theorem family (q : Nat) (lo : 2100≤q) (hi : q<2168) :
    sumDiv q (wList anchor) 0 ≤ 380483885510 ∨ Ankeny.Checker.checkGen q 117=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=380483885510) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2100.fallback
    · exact Q2106.fallback
    · exact Q2112.fallback
    · exact Q2124.fallback
    · exact Q2130.fallback
    · exact Q2136.fallback
    · exact Q2142.fallback
    · exact Q2160.fallback
    · exact Q2166.fallback
def rowData : List FM06.LowerRows.Row := [⟨2100,2102,11301,11302⟩, ⟨2102,2104,11302,11303⟩, ⟨2104,2106,11303,11305⟩, ⟨2106,2108,11305,11306⟩, ⟨2108,2110,11306,11308⟩, ⟨2110,2112,11308,11309⟩, ⟨2112,2114,11309,11310⟩, ⟨2114,2116,11310,11312⟩, ⟨2116,2118,11312,11313⟩, ⟨2118,2120,11313,11315⟩, ⟨2120,2122,11315,11316⟩, ⟨2122,2124,11316,11317⟩, ⟨2124,2126,11317,11319⟩, ⟨2126,2128,11319,11320⟩, ⟨2128,2130,11320,11321⟩, ⟨2130,2132,11321,11323⟩, ⟨2132,2134,11323,11324⟩, ⟨2134,2136,11324,11326⟩, ⟨2136,2138,11326,11327⟩, ⟨2138,2140,11327,11328⟩, ⟨2140,2142,11328,11330⟩, ⟨2142,2144,11330,11331⟩, ⟨2144,2146,11331,11333⟩, ⟨2146,2148,11333,11334⟩, ⟨2148,2150,11334,11335⟩, ⟨2150,2152,11335,11337⟩, ⟨2152,2154,11337,11338⟩, ⟨2154,2156,11338,11339⟩, ⟨2156,2158,11339,11341⟩, ⟨2158,2160,11341,11342⟩, ⟨2160,2162,11342,11344⟩, ⟨2162,2164,11344,11345⟩, ⟨2164,2166,11345,11346⟩, ⟨2166,2168,11346,11348⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 2100 2168) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N117
namespace FM06.Chunk0NextSum_118
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 100000
open W03Uniform.Tables
theorem s_0_29 : terms 118 entries 0 29 = (76681198021670699636833/30632679168000000000000 : Rat) := by
  decide +kernel
theorem s_29_30 : terms 118 entries 29 30 = (88415182445958039625611279/184021108166389760000000000 : Rat) := by
  decide +kernel
theorem s_0_59 : terms 118 entries 0 59 = (3977033745299597651493703164738259/1332915492253906788864000000000000 : Rat) := by
  rw [terms_split 118 entries 0 29 30, s_0_29, s_29_30]
  decide +kernel
theorem s_59_30 : terms 118 entries 59 30 = (69417591013729599846431741/377620455943203840000000000 : Rat) := by
  decide +kernel
theorem s_89_30 : terms 118 entries 89 30 = (241502727844627633971843123/5720724241411177676800000000 : Rat) := by
  decide +kernel
theorem s_59_60 : terms 118 entries 59 60 = (40412743800717144976689817009320450834659/178782317297324204555015951708160000000000 : Rat) := by
  rw [terms_split 118 entries 59 30 30, s_59_30, s_89_30]
  decide +kernel
theorem s_0_119 : terms 118 entries 0 119 = (52751622173126202452477061406708427916834921361818638922691/16434782760820605364513407062218445799211287936000000000000 : Rat) := by
  rw [terms_split 118 entries 0 59 60, s_0_59, s_59_60]
  decide +kernel
theorem cesaro : cesLo 118 = (52751622173126202452477061406708427916834921361818638922691/16434782760820605364513407062218445799211287936000000000000 : Rat) := by
  rw [ces_terms_cap 118 700 (by decide), primes_eq, entries_eq]
  exact s_0_119
end FM06.Chunk0NextSum_118
namespace FM06.Lower.C0.Chunk0Next.N118
open LLS.Check W03Uniform W03Analytic
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
open FM06.C11
def base : BD := ⟨118, (5695225/524288 : Rat), (11390451/1048576 : Rat), (48846081795741/10240000000000 : Rat), (95416041607/20000000000 : Rat), (0/1 : Rat), (0/1 : Rat), (52751622173126202452477061406708427916834921361818638922691/16434782760820605364513407062218445799211287936000000000000 : Rat)⟩
def anchor : BD := endpoints base 0 (1234343503059/160000000000 : Rat)
theorem core_eq : coreData 118 = base := by
  unfold coreData; simp only [show 118<NP by decide,ite_true,FM06.Chunk0NextSum_118.cesaro]
  unfold base; congr 1 <;> decide +kernel
theorem side : sideOK anchor = true := by decide +kernel
theorem positiveK : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2 := by decide +kernel
theorem weights_ok : wListOK anchor = true := by
  rw [ok_entries,slice_entries anchor.x (by decide),WeightData.table_eq]; decide +kernel
theorem room : ((383181488851+1 : Nat) : Rat) ≤ Bq anchor*(SC : Rat) := by decide +kernel
def weights : List (Nat × Nat) := [(2,231971820488), (3,147634651534), (5,93529446407), (7,79133938650), (11,63006779844), (13,57873436291), (17,50456106686), (19,47657274655), (23,43196830794), (29,38325575481), (31,37024905971), (37,33778719983), (41,32021733610), (43,31237448907), (47,29821220640), (53,28002761803), (59,26470060055), (61,26007902661), (67,24753120512), (71,24004275089), (73,23653434818), (79,22680365241), (83,22090955180), (89,21282108720), (97,20321440363), (101,19882986235), (103,19676136433), (107,19273091765), (109,19081631146), (113,18712683301)]
theorem same_weights : wList anchor = weights := by rw [table anchor (by decide)]; decide +kernel
theorem candidates_eq : FM06.Chunk0.CRT.budgetMisses 2168 2240 383181488851 weights = [2170, 2178, 2184, 2190, 2196, 2200, 2208, 2210, 2214, 2220, 2226, 2232] := by decide +kernel
theorem family (q : Nat) (lo : 2168≤q) (hi : q<2240) :
    sumDiv q (wList anchor) 0 ≤ 383181488851 ∨ Ankeny.Checker.checkGen q 118=true := by
  rw [same_weights]
  rcases FM06.Chunk0.CRT.passes_or_mem (budget:=383181488851) weights lo hi with good | bad
  · exact .inl good
  · rw [candidates_eq] at bad
    simp only [List.mem_cons, List.not_mem_nil, or_false] at bad
    apply Or.inr
    rcases bad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Q2170.fallback
    · exact Q2178.fallback
    · exact Q2184.fallback
    · exact Q2190.fallback
    · exact Q2196.fallback
    · exact Q2200.fallback
    · exact Q2208.fallback
    · exact Q2210.fallback
    · exact Q2214.fallback
    · exact Q2220.fallback
    · exact Q2226.fallback
    · exact Q2232.fallback
def rowData : List FM06.LowerRows.Row := [⟨2168,2170,11348,11349⟩, ⟨2170,2172,11349,11350⟩, ⟨2172,2174,11350,11352⟩, ⟨2174,2176,11352,11353⟩, ⟨2176,2178,11353,11354⟩, ⟨2178,2180,11354,11356⟩, ⟨2180,2182,11356,11357⟩, ⟨2182,2184,11357,11358⟩, ⟨2184,2186,11358,11360⟩, ⟨2186,2188,11360,11361⟩, ⟨2188,2190,11361,11363⟩, ⟨2190,2192,11363,11364⟩, ⟨2192,2194,11364,11365⟩, ⟨2194,2196,11365,11367⟩, ⟨2196,2198,11367,11368⟩, ⟨2198,2200,11368,11369⟩, ⟨2200,2202,11369,11371⟩, ⟨2202,2204,11371,11372⟩, ⟨2204,2206,11372,11373⟩, ⟨2206,2208,11373,11375⟩, ⟨2208,2210,11375,11376⟩, ⟨2210,2212,11376,11377⟩, ⟨2212,2214,11377,11379⟩, ⟨2214,2216,11379,11380⟩, ⟨2216,2218,11380,11381⟩, ⟨2218,2220,11381,11383⟩, ⟨2220,2222,11383,11384⟩, ⟨2222,2224,11384,11385⟩, ⟨2224,2226,11385,11387⟩, ⟨2226,2228,11387,11388⟩, ⟨2228,2230,11388,11389⟩, ⟨2230,2232,11389,11391⟩, ⟨2232,2234,11391,11392⟩, ⟨2234,2236,11392,11393⟩, ⟨2236,2238,11393,11395⟩, ⟨2238,2240,11395,11396⟩]
theorem rowDataOK : rowData.all (FM06.LowerRows.rowOK anchor 2168 2240) = true := by decide +kernel
def blocks : BlockList := rowData.map FM06.LowerRows.Row.pair
theorem all_blocks : accepted 1024 blocks :=
  FM06.LowerRows.all_accepted base anchor core_eq rfl (by decide) side (by decide)
    weights_ok positiveK room rowDataOK family
end FM06.Lower.C0.Chunk0Next.N118
