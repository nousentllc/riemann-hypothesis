import Schedule
namespace FM06.Dyadic
open LLS.Check
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000
def rows300 : List Row := [(86481,16793), (87059,16803), (87638,16813), (88219,16823), (88803,16832), (89388,16842), (89975,16852), (90564,16861), (91155,16871), (91748,16881)]
theorem verify300 : walk 300 rows300 = true := by decide +kernel
theorem span300 : Span 300 310 := walk_sound _ _ verify300
def rows310 : List Row := [(92343,16890), (92939,16900), (93538,16909), (94139,16919), (94741,16928), (95345,16937), (95952,16947), (96560,16956), (97170,16965), (97782,16975)]
theorem verify310 : walk 310 rows310 = true := by decide +kernel
theorem span310 : Span 310 320 := walk_sound _ _ verify310
def rows320 : List Row := [(98396,16984), (99012,16993), (99630,17002), (100250,17011), (100872,17021), (101495,17030), (102121,17039), (102748,17048), (103378,17057), (104009,17066)]
theorem verify320 : walk 320 rows320 = true := by decide +kernel
theorem span320 : Span 320 330 := walk_sound _ _ verify320
def rows330 : List Row := [(104642,17075), (105277,17084), (105914,17093), (106553,17102), (107194,17110), (107837,17119), (108482,17128), (109129,17137), (109777,17146), (110428,17154)]
theorem verify330 : walk 330 rows330 = true := by decide +kernel
theorem span330 : Span 330 340 := walk_sound _ _ verify330
def rows340 : List Row := [(111080,17163), (111735,17172), (112391,17180), (113049,17189), (113709,17198), (114371,17206), (115035,17215), (115701,17223), (116369,17232), (117039,17240)]
theorem verify340 : walk 340 rows340 = true := by decide +kernel
theorem span340 : Span 340 350 := walk_sound _ _ verify340
def rows350 : List Row := [(117710,17249), (118384,17257), (119060,17266), (119737,17274), (120416,17282), (121098,17291), (121781,17299), (122466,17307), (123153,17315), (123842,17324)]
theorem verify350 : walk 350 rows350 = true := by decide +kernel
theorem span350 : Span 350 360 := walk_sound _ _ verify350
def rows360 : List Row := [(124533,17332), (125226,17340), (125920,17348), (126617,17356), (127316,17365), (128016,17373), (128719,17381), (129423,17389), (130129,17397), (130837,17405)]
theorem verify360 : walk 360 rows360 = true := by decide +kernel
theorem span360 : Span 360 370 := walk_sound _ _ verify360
def rows370 : List Row := [(131548,17413), (132260,17421), (132974,17429), (133689,17437), (134407,17445), (135127,17453), (135849,17460), (136572,17468), (137298,17476), (138025,17484)]
theorem verify370 : walk 370 rows370 = true := by decide +kernel
theorem span370 : Span 370 380 := walk_sound _ _ verify370
def rows380 : List Row := [(138754,17492), (139486,17499), (140219,17507), (140954,17515), (141691,17523), (142430,17530), (143171,17538), (143913,17546), (144658,17553), (145405,17561)]
theorem verify380 : walk 380 rows380 = true := by decide +kernel
theorem span380 : Span 380 390 := walk_sound _ _ verify380
def rows390 : List Row := [(146153,17568), (146904,17576), (147656,17584), (148410,17591), (149167,17599), (149925,17606), (150685,17614), (151447,17621), (152211,17628), (152977,17636)]
theorem verify390 : walk 390 rows390 = true := by decide +kernel
theorem span390 : Span 390 400 := walk_sound _ _ verify390
def rows400 : List Row := [(153744,17643), (154514,17651), (155286,17658), (156059,17665), (156835,17673), (157612,17680), (158391,17687), (159173,17694), (159956,17702), (160741,17709)]
theorem verify400 : walk 400 rows400 = true := by decide +kernel
theorem span400 : Span 400 410 := walk_sound _ _ verify400
def rows410 : List Row := [(161528,17716), (162317,17723), (163108,17731), (163900,17738), (164695,17745), (165492,17752), (166290,17759), (167090,17766), (167893,17773), (168697,17780)]
theorem verify410 : walk 410 rows410 = true := by decide +kernel
theorem span410 : Span 410 420 := walk_sound _ _ verify410
def rows420 : List Row := [(169503,17787), (170311,17794), (171121,17801), (171933,17808), (172747,17815), (173563,17822), (174381,17829), (175201,17836), (176022,17843), (176846,17850)]
theorem verify420 : walk 420 rows420 = true := by decide +kernel
theorem span420 : Span 420 430 := walk_sound _ _ verify420
def rows430 : List Row := [(177671,17857), (178498,17864), (179328,17871), (180159,17877), (180992,17884), (181827,17891), (182664,17898), (183503,17905), (184344,17911), (185186,17918)]
theorem verify430 : walk 430 rows430 = true := by decide +kernel
theorem span430 : Span 430 440 := walk_sound _ _ verify430
def rows440 : List Row := [(186031,17925), (186877,17932), (187726,17938), (188576,17945), (189429,17952), (190283,17958), (191139,17965), (191997,17971), (192857,17978), (193719,17985)]
theorem verify440 : walk 440 rows440 = true := by decide +kernel
theorem span440 : Span 440 450 := walk_sound _ _ verify440
def rows450 : List Row := [(194583,17991), (195449,17998), (196316,18004), (197186,18011), (198058,18017), (198931,18024), (199806,18030), (200684,18037), (201563,18043), (202444,18050)]
theorem verify450 : walk 450 rows450 = true := by decide +kernel
theorem span450 : Span 450 460 := walk_sound _ _ verify450
def rows460 : List Row := [(203327,18056), (204212,18063), (205099,18069), (205988,18075), (206879,18082), (207771,18088), (208666,18094), (209563,18101), (210461,18107), (211361,18113)]
theorem verify460 : walk 460 rows460 = true := by decide +kernel
theorem span460 : Span 460 470 := walk_sound _ _ verify460
def rows470 : List Row := [(212264,18120), (213168,18126), (214074,18132), (214982,18138), (215892,18145), (216804,18151), (217718,18157), (218633,18163), (219551,18170), (220471,18176)]
theorem verify470 : walk 470 rows470 = true := by decide +kernel
theorem span470 : Span 470 480 := walk_sound _ _ verify470
def rows480 : List Row := [(221392,18182), (222316,18188), (223241,18194), (224168,18200), (225098,18206), (226029,18213), (226962,18219), (227897,18225), (228834,18231), (229772,18237)]
theorem verify480 : walk 480 rows480 = true := by decide +kernel
theorem span480 : Span 480 490 := walk_sound _ _ verify480
def rows490 : List Row := [(230713,18243), (231656,18249), (232600,18255), (233547,18261), (234495,18267), (235445,18273), (236398,18279), (237352,18285), (238308,18291), (239266,18297)]
theorem verify490 : walk 490 rows490 = true := by decide +kernel
theorem span490 : Span 490 500 := walk_sound _ _ verify490
theorem batch200 : Span 300 500 := merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (span300) span310) span320) span330) span340) span350) span360) span370) span380) span390) span400) span410) span420) span430) span440) span450) span460) span470) span480) span490
end FM06.Dyadic
