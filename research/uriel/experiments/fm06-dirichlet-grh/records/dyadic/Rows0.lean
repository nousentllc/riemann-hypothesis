import Schedule
namespace FM06.Dyadic
open LLS.Check
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000
def rows100 : List Row := [(9609,13547), (9802,13577), (9997,13606), (10194,13635), (10393,13663), (10593,13691), (10796,13719), (11001,13747), (11208,13775), (11416,13802)]
theorem verify100 : walk 100 rows100 = true := by decide +kernel
theorem span100 : Span 100 110 := walk_sound _ _ verify100
def rows110 : List Row := [(11626,13829), (11839,13856), (12053,13882), (12269,13908), (12487,13934), (12707,13960), (12929,13986), (13153,14011), (13379,14036), (13607,14061)]
theorem verify110 : walk 110 rows110 = true := by decide +kernel
theorem span110 : Span 110 120 := walk_sound _ _ verify110
def rows120 : List Row := [(13837,14086), (14068,14110), (14302,14135), (14537,14159), (14774,14183), (15014,14206), (15255,14230), (15498,14253), (15743,14277), (15990,14300)]
theorem verify120 : walk 120 rows120 = true := by decide +kernel
theorem span120 : Span 120 130 := walk_sound _ _ verify120
def rows130 : List Row := [(16239,14322), (16490,14345), (16742,14367), (16997,14390), (17254,14412), (17512,14434), (17772,14456), (18035,14477), (18299,14499), (18565,14520)]
theorem verify130 : walk 130 rows130 = true := by decide +kernel
theorem span130 : Span 130 140 := walk_sound _ _ verify130
def rows140 : List Row := [(18833,14541), (19103,14562), (19375,14583), (19649,14604), (19925,14625), (20203,14645), (20482,14665), (20764,14685), (21047,14705), (21333,14725)]
theorem verify140 : walk 140 rows140 = true := by decide +kernel
theorem span140 : Span 140 150 := walk_sound _ _ verify140
def rows150 : List Row := [(21620,14745), (21909,14765), (22200,14784), (22493,14804), (22788,14823), (23085,14842), (23384,14861), (23685,14880), (23988,14899), (24292,14917)]
theorem verify150 : walk 150 rows150 = true := by decide +kernel
theorem span150 : Span 150 160 := walk_sound _ _ verify150
def rows160 : List Row := [(24599,14936), (24907,14954), (25218,14973), (25530,14991), (25844,15009), (26160,15027), (26478,15045), (26798,15062), (27120,15080), (27444,15098)]
theorem verify160 : walk 160 rows160 = true := by decide +kernel
theorem span160 : Span 160 170 := walk_sound _ _ verify160
def rows170 : List Row := [(27770,15115), (28097,15132), (28427,15150), (28758,15167), (29092,15184), (29427,15201), (29765,15218), (30104,15234), (30445,15251), (30788,15267)]
theorem verify170 : walk 170 rows170 = true := by decide +kernel
theorem span170 : Span 170 180 := walk_sound _ _ verify170
def rows180 : List Row := [(31133,15284), (31480,15300), (31829,15317), (32179,15333), (32532,15349), (32887,15365), (33243,15381), (33601,15397), (33962,15412), (34324,15428)]
theorem verify180 : walk 180 rows180 = true := by decide +kernel
theorem span180 : Span 180 190 := walk_sound _ _ verify180
def rows190 : List Row := [(34688,15444), (35054,15459), (35422,15475), (35792,15490), (36164,15505), (36538,15520), (36914,15536), (37291,15551), (37671,15565), (38052,15580)]
theorem verify190 : walk 190 rows190 = true := by decide +kernel
theorem span190 : Span 190 200 := walk_sound _ _ verify190
def rows200 : List Row := [(38436,15595), (38821,15610), (39208,15625), (39597,15639), (39989,15654), (40382,15668), (40777,15683), (41173,15697), (41572,15711), (41973,15725)]
theorem verify200 : walk 200 rows200 = true := by decide +kernel
theorem span200 : Span 200 210 := walk_sound _ _ verify200
def rows210 : List Row := [(42375,15739), (42780,15753), (43186,15767), (43595,15781), (44005,15795), (44417,15809), (44832,15823), (45248,15836), (45666,15850), (46086,15863)]
theorem verify210 : walk 210 rows210 = true := by decide +kernel
theorem span210 : Span 210 220 := walk_sound _ _ verify210
def rows220 : List Row := [(46507,15877), (46931,15890), (47357,15904), (47784,15917), (48214,15930), (48645,15943), (49079,15956), (49514,15969), (49951,15982), (50390,15995)]
theorem verify220 : walk 220 rows220 = true := by decide +kernel
theorem span220 : Span 220 230 := walk_sound _ _ verify220
def rows230 : List Row := [(50831,16008), (51274,16021), (51719,16034), (52166,16046), (52615,16059), (53066,16072), (53518,16084), (53973,16097), (54429,16109), (54887,16122)]
theorem verify230 : walk 230 rows230 = true := by decide +kernel
theorem span230 : Span 230 240 := walk_sound _ _ verify230
def rows240 : List Row := [(55348,16134), (55810,16146), (56274,16158), (56740,16171), (57208,16183), (57678,16195), (58150,16207), (58623,16219), (59099,16231), (59577,16243)]
theorem verify240 : walk 240 rows240 = true := by decide +kernel
theorem span240 : Span 240 250 := walk_sound _ _ verify240
def rows250 : List Row := [(60056,16254), (60538,16266), (61021,16278), (61506,16290), (61993,16301), (62482,16313), (62973,16325), (63466,16336), (63961,16348), (64458,16359)]
theorem verify250 : walk 250 rows250 = true := by decide +kernel
theorem span250 : Span 250 260 := walk_sound _ _ verify250
def rows260 : List Row := [(64957,16370), (65457,16382), (65960,16393), (66464,16404), (66971,16415), (67479,16427), (67989,16438), (68502,16449), (69016,16460), (69532,16471)]
theorem verify260 : walk 260 rows260 = true := by decide +kernel
theorem span260 : Span 260 270 := walk_sound _ _ verify260
def rows270 : List Row := [(70050,16482), (70569,16493), (71091,16504), (71615,16515), (72140,16525), (72668,16536), (73197,16547), (73729,16558), (74262,16568), (74797,16579)]
theorem verify270 : walk 270 rows270 = true := by decide +kernel
theorem span270 : Span 270 280 := walk_sound _ _ verify270
def rows280 : List Row := [(75335,16589), (75874,16600), (76415,16610), (76958,16621), (77502,16631), (78049,16642), (78598,16652), (79148,16662), (79701,16673), (80255,16683)]
theorem verify280 : walk 280 rows280 = true := by decide +kernel
theorem span280 : Span 280 290 := walk_sound _ _ verify280
def rows290 : List Row := [(80812,16693), (81370,16703), (81930,16713), (82492,16723), (83056,16733), (83622,16744), (84190,16754), (84760,16764), (85332,16773), (85905,16783)]
theorem verify290 : walk 290 rows290 = true := by decide +kernel
theorem span290 : Span 290 300 := walk_sound _ _ verify290
theorem batch0 : Span 100 300 := merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (span100) span110) span120) span130) span140) span150) span160) span170) span180) span190) span200) span210) span220) span230) span240) span250) span260) span270) span280) span290
end FM06.Dyadic
