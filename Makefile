.PHONY: build test dogfood check clean

LAKE ?= lake

build:
	$(LAKE) build

test: build
	$(LAKE) exe pare-lean --version

dogfood: build
	$(LAKE) exe pare-lean check

check: build test dogfood

clean:
	$(LAKE) clean
