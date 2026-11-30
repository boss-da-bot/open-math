# macOS arm64 (also works on Linux). Builds the vendored CaDiCaL 3.1.0 and pathprop for N <= 256 / 512 / 1024.
CXX ?= clang++
CXXFLAGS = -O3 -std=c++17 -DNDEBUG
CAD = vendor/cadical
all: bin/pp256 bin/pp512 bin/pp1024 bin/cadical
$(CAD)/build/libcadical.a:
	cd $(CAD) && CXX=$(CXX) ./configure && $(MAKE) -j8
bin/cadical: $(CAD)/build/libcadical.a
	mkdir -p bin && cp $(CAD)/build/cadical bin/cadical
bin/pp%: pathprop.cpp $(CAD)/build/libcadical.a
	mkdir -p bin && $(CXX) $(CXXFLAGS) -DMAXN_=$* -I$(CAD)/src pathprop.cpp $(CAD)/build/libcadical.a -o $@
clean:
	rm -rf bin; cd $(CAD) && rm -rf build
